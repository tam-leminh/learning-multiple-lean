module

public import GraphSweep

/-! Ordered maximum by a nested scan with explicit score calls and a zero option. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical ENNReal Topology RealInnerProductSpace
namespace GraphClustering.GraphSweep

open Degree LocalLaw CandidateNet Inference Cube Replicate GraphClustering.Cycle MatrixSearch

variable {I Ω : Type} {m j : ℕ} {xs : List (List (I × ℝ))} {B : ℕ}
  {pay : ℕ → I → ℕ} {eval : ℕ → I → Option ℝ}


/-- A failed usability check returns none. Each successful call supplies the unpenalized
score. The two constants indexed by the level are fixed before observing the data. -/
def scanLevel (m j : ℕ) (eval : ℕ → I → Option ℝ) (init : ℝ × ℝ) :
    List (I × ℝ) → ℝ × ℝ
  | [] => init
  | a :: as =>
    let next := scanLevel m j eval init as
    match eval j a.1 with
    | none => next
    | some r =>
      let t := r - cycleTime m j - searchPenalty j
      if next.1 ≤ t then (t,a.2) else next

/-- Rows and levels are processed from the tail. A tie is won by the
earlier packet in the supplied sweep. -/
def scan (m : ℕ) (eval : ℕ → I → Option ℝ) (j : ℕ) :
    List (List (I × ℝ)) → ℝ × ℝ
  | [] => (0,0)
  | us :: rest => scanLevel m j eval (scan m eval (j+1) rest) us

theorem scanLevel_eq (m j : ℕ) (keep : I → Bool) (V : ℕ → I → Ω → ℝ) (y : Ω)
    (us : List (I × ℝ)) (rest : List (ℕ × I × ℝ))
    (h : ∀ a ∈ us, eval j a.1 = if keep a.1 then some (V j a.1 y) else none) :
    scanLevel m j eval (General.select (objective m V) rest y) us =
      General.select (objective m V)
        (((us.map (Prod.mk j)).filter fun a => keep a.2.1) ++ rest) y := by
  induction us with
  | nil => simp [scanLevel]
  | cons a us ih =>
    rw [scanLevel, ih (fun b hb => h b (List.mem_cons_of_mem _ hb)), h a List.mem_cons_self]
    cases ha : keep a.1 <;> simp only [List.map_cons, List.filter_cons, ha, Bool.false_eq_true,
      ↓reduceIte, List.cons_append, General.select, objective]
    split <;> simp_all only [↓reduceIte]

theorem scan_eq (m j : ℕ) (keep : I → Bool) (V : ℕ → I → Ω → ℝ) (y : Ω)
    (h : ∀ a ∈ tag j xs, eval a.1 a.2.1 = if keep a.2.1 then some (V a.1 a.2.1 y) else none) :
    scan m eval j xs =
      General.select (objective m V) ((tag j xs).filter fun a => keep a.2.1) y := by
  induction xs generalizing j with
  | nil => simp [scan,tag,General.select]
  | cons us rest ih =>
    rw [tag] at h
    rw [scan, ih (j+1) (fun a ha => h a (List.mem_append_right _ ha)), tag, List.filter_append]
    exact scanLevel_eq _ _ _ _ _ _ _ fun a ha =>
      h (j,a) (List.mem_append_left _ (List.mem_map.mpr ⟨a,ha,rfl⟩))

/-- Pay includes the normalization tests and the score when available.
The extra 24 pays for list traversal, the call and return with packet references,
testing the return tag, reading two level literals, two subtractions,
a comparison, branching and copying the winning pair. Charge all branches. -/
def levelWork (pay : ℕ → I → ℕ) (j : ℕ) : List (I × ℝ) → ℕ
  | [] => 1
  | a :: as => levelWork pay j as + pay j a.1 + 24

/-- Outer traversal, incrementing the level and passing the pending pair cost
at most 16 per level. Charge the zero initialization and final return too. -/
def scanWork (pay : ℕ → I → ℕ) (j : ℕ) : List (List (I × ℝ)) → ℕ
  | [] => 8
  | us :: rest => scanWork pay (j+1) rest + levelWork pay j us + 16

theorem level_bound (us : List (I × ℝ)) (h : ∀ a ∈ us, pay j a.1 ≤ B) :
    levelWork pay j us ≤ 1 + us.length * (B+24) := by
  induction us with
  | nil => simp [levelWork]
  | cons a us ih =>
    rw [levelWork, List.length_cons, Nat.add_mul, Nat.one_mul]
    have := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    have := h a List.mem_cons_self
    omega

theorem scan_bound (h : ∀ a ∈ tag j xs, pay a.1 a.2.1 ≤ B) :
    scanWork pay j xs ≤ 8 + ((tag j xs).length + xs.length) * (B+24) := by
  induction xs generalizing j with
  | nil => simp [tag, scanWork]
  | cons us rest ih =>
    rw [tag] at h
    have hr := ih (j := j+1) (fun a ha => h a (List.mem_append_right _ ha))
    have hl : levelWork pay j us ≤ 1 + us.length * (B+24) :=
      level_bound us fun a ha =>
        h (j,a) (List.mem_append_left _ (List.mem_map.mpr ⟨a,ha,rfl⟩))
    rw [scanWork, tag, List.length_append, List.length_map, List.length_cons]
    simp only [Nat.add_mul, Nat.one_mul] at hr ⊢
    omega

open GraphApprox GraphSearch

variable {ℓ n p R : ℕ} [NeZero ℓ] [NeZero m] {F : Classes ℓ} {B₁ B₂ : ℝ}
  {g : Given} {S : Setup F B₁} {a : CandidateNet.Info}
  {colors : Fin m → Colors n B₂ R} {Y : Obs m n p ℓ}

/-- Only packets on the enumerated lists require a guarantee. Their evaluator
includes its usability test, and returns the unpenalized score on success. -/
def Evaluates (S : Setup F B₁) (B₂ : ℝ) (g : Given) (a : CandidateNet.Info)
    (colors : Fin m → Colors n B₂ R) (Y : Obs m n p ℓ)
    (eval : ℕ → Triple ℓ → Option ℝ) (pay : ℕ → Triple ℓ → ℕ) (B : ℕ) : Prop :=
  ∀ j ∈ Icc 1 (searchHorizon n), ∀ e ∈ S.net n (fitFirst F Y.1) g a j,
    (eval j e = if GraphApprox.usable F B₂ colors Y.1 e then
      some (GraphApprox.value F B₂ colors Y.1 j e Y.2) else none) ∧ pay j e ≤ B

theorem Evaluates.run {eval : ℕ → Triple ℓ → Option ℝ} {pay : ℕ → Triple ℓ → ℕ}
    (h : Evaluates S B₂ g a colors Y eval pay B) (hc : S.computable n) :
    let xs := rows S g a (Y.1 0).1
    (scan m eval 1 xs).2 = estimate S B₂ g a colors Y ∧
      scanWork pay 1 xs ≤ 8 + totalCost F * (n+1)^bound ℓ * (B+24) := by
  intro xs
  have hh (v : ℕ × Work.Packet ℓ) (hv : v ∈ tag 1 xs) :
      (eval v.1 v.2.1 = if decide (GraphApprox.usable F B₂ colors Y.1 v.2.1) then
        some (GraphApprox.value F B₂ colors Y.1 v.1 v.2.1 Y.2) else none) ∧
        pay v.1 v.2.1 ≤ B := by
    obtain ⟨j,e,r⟩ := v
    obtain ⟨hj,he,_⟩ := (mem_rows hc g a (Y.1 0).1 j e r).mp hv
    simp only [decide_eq_true_eq]
    exact h j hj e he
  constructor
  · rw [scan_eq m 1 (fun e => decide (GraphApprox.usable F B₂ colors Y.1 e))
      (GraphApprox.value F B₂ colors Y.1) Y.2 (fun v hv => (hh v hv).1)]
    rfl
  exact (scan_bound (B := B) (fun v hv => (hh v hv).2)).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (rows_size S hc g a (Y.1 0).1)) _)

/-- The same preprocessing and sweep instructions work for all inputs, feature
widths and colors. The total includes every call to the supplied packet evaluator. -/
theorem program (S : Setup F B₁) (B₂ : ℝ) (g : Given) (m : ℕ) [NeZero m] :
    ∀ᶠ n : ℕ in atTop, ∃ a : Pre ℓ n, ∃ c : Work.Machine ℓ,
      ∀ {p R B : ℕ} (info : CandidateNet.Info) (colors : Fin m → Colors n B₂ R)
        (Y : Obs m n p ℓ) (eval : ℕ → Triple ℓ → Option ℝ) (pay : ℕ → Triple ℓ → ℕ),
      Evaluates S B₂ g info colors Y eval pay B →
      let d := degreeInput (Y.1 0).1
      let x := S.input a d info
      let k := searchHorizon n
      let xs := c.sweep k x
      a.Safe F d ∧ a.output F d = CandidateNet.fit F (Y.1 0).1 ∧ c.sweepSafe k x ∧
        (scan m eval 1 xs).2 = estimate S B₂ g info colors Y ∧
        a.ops + c.sweepWork k x + scanWork pay 1 xs ≤
          8 + totalCost F * (n+1)^bound ℓ * (B+25) := by
  filter_upwards [S.program] with n hn
  obtain ⟨a,c,hc⟩ := rows_program hn g
  refine ⟨a,c,?_⟩
  intro p R B info colors Y eval pay h d x k xs
  obtain ⟨hs,he,ht,hw,hr⟩ := hc (Y.1 0).1 info
  have hu := h.run hn
  dsimp only at hu
  rw [hr] at hu
  refine ⟨hs,he,ht,hu.1,(Nat.add_le_add hw hu.2).trans_eq ?_⟩
  ring

end GraphClustering.GraphSweep
end
