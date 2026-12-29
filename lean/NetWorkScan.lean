module

public import NetWorkRow

/-! Testing sup-norm separation, scanning the retained list and the cost of thinning. -/

@[expose] public section
noncomputable section
open Finset Filter Real GraphClustering.Degree GraphClustering.Cube GraphClustering.NetEval
open scoped Topology Classical
namespace GraphClustering.CandidateNet.Work

variable {ℓ : ℕ} {r : ℝ}


inductive CompareSlot (ℓ : ℕ) where
  | leftQ (i : Fin ℓ)
  | leftR (i : Fin ℓ)
  | rightQ (i : Fin ℓ)
  | rightR (i : Fin ℓ)
  | leftT
  | rightT
  | radius

abbrev Pair (ℓ : ℕ) := ℝ × Triple ℓ × Triple ℓ

def pairEnv (z : Pair ℓ) : CompareSlot ℓ → ℝ
  | .leftQ i => z.2.1.1 i
  | .leftR i => z.2.1.2.1 i
  | .rightQ i => z.2.2.1 i
  | .rightR i => z.2.2.2.1 i
  | .leftT => z.2.1.2.2
  | .rightT => z.2.2.2.2
  | .radius => z.1

def sepOps (ℓ : ℕ) := 36*ℓ + 23

def Separates (s : Expr (CompareSlot ℓ)) :=
  ∀ z : Pair ℓ, 0 ≤ z.1 → s.safe (pairEnv z) ∧
    (1 ≤ s.eval (pairEnv z) ↔ z.1 < dist z.2.1 z.2.2)

theorem sep_exists (ℓ : ℕ) : ∃ s : Expr (CompareSlot ℓ), s.ops ≤ sepOps ℓ ∧ Separates s := by
  let P := fun z : Pair ℓ => 0 ≤ z.1
  have hc (a b : CompareSlot ℓ) : Tests pairEnv P
      (fun z => |pairEnv z a - pairEnv z b| ≤ z.1) 17 :=
    ((Scalar.read pairEnv a).sub (Scalar.read pairEnv b)).abs.le (Scalar.read pairEnv .radius)
  have hq := Tests.all_fin (k := ℓ) _ (fun i => hc (.leftQ i) (.rightQ i))
  have hr := Tests.all_fin (k := ℓ) _ (fun i => hc (.leftR i) (.rightR i))
  have hh := (hq.and (hr.and (hc .leftT .rightT))).not
  refine (Tests.unpack (a := sepOps ℓ) (P := fun z : Pair ℓ => z.1 < dist z.2.1 z.2.2)
    ((hh.mono (by unfold sepOps; omega)).congr ?_))
  intro z hz
  rw [← not_le,Prod.dist_eq,Prod.dist_eq (x := z.2.1.2),max_le_iff,max_le_iff,
    dist_pi_le_iff hz,dist_pi_le_iff hz]
  simp only [pairEnv,Real.dist_eq]

def scan (s : Expr (CompareSlot ℓ)) (r : ℝ) (x : Packet ℓ) : List (Packet ℓ) → Bool
  | [] => true
  | y :: ys =>
    if 1 ≤ s.eval (pairEnv (r,x.1,y.1)) then scan s r x ys else false

theorem scan_true {s : Expr (CompareSlot ℓ)} (hs : Separates s) (hr : 0 ≤ r)
    (x : Packet ℓ) (ys : List (Packet ℓ)) :
    scan s r x ys = true ↔ ∀ y ∈ ys, r < dist x.1 y.1 := by
  induction ys with
  | nil => simp [scan]
  | cons y ys ih =>
    rw [scan]
    have he := (hs (r,x.1,y.1) hr).2
    by_cases hy : r < dist x.1 y.1
    · simp [he.mpr hy,hy,ih]
    · simp [he.not.mpr hy,hy]

def select (s : Expr (CompareSlot ℓ)) (r : ℝ) : List (Packet ℓ) → List (Packet ℓ)
  | [] => []
  | x :: xs =>
    let ys := select s r xs
    if scan s r x ys then x :: ys else ys

theorem select_length (s : Expr (CompareSlot ℓ)) (r : ℝ) (xs : List (Packet ℓ)) :
    (select s r xs).length ≤ xs.length := by
  induction xs with
  | nil => simp [select]
  | cons x xs ih =>
    rw [select]
    dsimp only
    split <;> simp only [List.length_cons] <;> omega

theorem select_mem (s : Expr (CompareSlot ℓ)) (r : ℝ) (xs : List (Packet ℓ)) :
    ∀ y ∈ select s r xs, y ∈ xs := by
  induction xs with
  | nil => simp [select]
  | cons x xs ih =>
    rw [select]
    dsimp only
    split
    · intro y hy
      exact List.mem_cons.mpr ((List.mem_cons.mp hy).imp id (ih y))
    · exact fun y hy => List.mem_cons_of_mem _ (ih y hy)

theorem select_nodup {s : Expr (CompareSlot ℓ)} (hs : Separates s) (hr : 0 ≤ r)
    (xs : List (Packet ℓ)) : ((select s r xs).map Prod.fst).Nodup := by
  induction xs with
  | nil => simp [select]
  | cons x xs ih =>
    rw [select]
    dsimp only
    split
    · rename_i h
      rw [List.map_cons,List.nodup_cons]
      refine ⟨?_,ih⟩
      intro hh
      obtain ⟨y,hy,he⟩ := List.mem_map.mp hh
      have hd := (scan_true hs hr x _).mp h y hy
      rw [he,dist_self] at hd
      exact hr.not_gt hd
    · exact ih

theorem select_eq {s : Expr (CompareSlot ℓ)} (hs : Separates s) (hr : 0 ≤ r)
    (xs : List (Packet ℓ)) :
    ((select s r xs).map Prod.fst).toFinset = thin r (xs.map Prod.fst) := by
  induction xs with
  | nil => simp [select,thin]
  | cons x xs ih =>
    rw [select,List.map_cons,thin,← ih]
    dsimp only
    have h : scan s r x (select s r xs) = true ↔
        ∀ y ∈ ((select s r xs).map Prod.fst).toFinset, r < dist x.1 y := by
      rw [scan_true hs hr]
      simp
    by_cases hx : scan s r x (select s r xs) = true
    · rw [ite_eq_left hx,ite_eq_left (h.mp hx),List.map_cons,List.toFinset_cons]
    · rw [ite_eq_right hx,ite_eq_right (h.not.mp hx)]

/-- Each nonempty step charges the arithmetic tree, the literal and
comparison, a branch, and list access and advance. The full scan is
budgeted even if a comparison fails. -/
def scanWork (s : Expr (CompareSlot ℓ)) : List (Packet ℓ) → ℕ
  | [] => 1
  | _ :: ys => charge s + 8 + scanWork s ys

def selectWork (s : Expr (CompareSlot ℓ)) (r : ℝ) : List (Packet ℓ) → ℕ
  | [] => 1
  | _ :: xs => selectWork s r xs + scanWork s (select s r xs) + 8

theorem scan_bound (s : Expr (CompareSlot ℓ)) (ys : List (Packet ℓ)) :
    scanWork s ys ≤ 1 + ys.length * (2 * s.ops + 8) := by
  induction ys with
  | nil => simp [scanWork]
  | cons y ys ih =>
    rw [scanWork,List.length_cons,Nat.add_mul,Nat.one_mul]
    have := charge_le s
    omega

theorem select_bound (s : Expr (CompareSlot ℓ)) (r : ℝ) (xs : List (Packet ℓ)) (N : ℕ)
    (h : xs.length ≤ N) :
    selectWork s r xs ≤ 1 + xs.length * (N * (2 * s.ops + 8) + 9) := by
  induction xs with
  | nil => simp [selectWork]
  | cons x xs ih =>
    have ht := (select_length s r xs).trans ((Nat.le_succ _).trans h)
    have hu := (scan_bound s (select s r xs)).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ ht) 1)
    have hv := ih ((Nat.le_succ _).trans h)
    rw [selectWork,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

end GraphClustering.CandidateNet.Work
end
