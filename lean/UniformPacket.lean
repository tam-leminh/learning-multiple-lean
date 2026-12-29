module

public import UniformPacketCost

/-! The uniform packet evaluator in the ordered graph search.
A packet receives the candidate and m computed path results. Each path
result is kept in registers for both the scale test and the score.
The caller provides a cost bound q for producing one such result. -/

@[expose] public section
noncomputable section
namespace GraphClustering.UniformPacket
open Finset Degree Inference CandidateNet Cube GraphClustering.Cycle GraphSample Replicate
open scoped Classical

variable {I : Type} {ℓ m n p K : ℕ} {F : Classes ℓ} {B₁ B₂ : ℝ}

def Safe (c : ℕ → Program m n p) (paths : I → Matrices m n) (Y : GraphSample.Data m n p) :=
  ∀ j e, (c j).Safe (paths e) Y

def level (c : Program m n p) (paths : I → Matrices m n) (Y : GraphSample.Data m n p) (init : ℝ × ℝ) :
    List (I × ℝ) → ℝ × ℝ
  | [] => init
  | a :: as =>
    let next := level c paths Y init as
    match c.eval (paths a.1) Y with
    | none => next
    | some r =>
      let t := r - c.time.eval Empty.elim - c.fee.eval Empty.elim
      if next.1 ≤ t then (t,a.2) else next

/-- Rows and levels are processed from the tail. A tie is won by the
earlier packet in the supplied sweep. -/
def scan (c : ℕ → Program m n p) (paths : I → Matrices m n) (Y : GraphSample.Data m n p) (j : ℕ) :
    List (List (I × ℝ)) → ℝ × ℝ
  | [] => (0,0)
  | us :: rest => level (c j) paths Y (scan c paths Y (j+1) rest) us

def call (c : ℕ → Program m n p) (paths : I → Matrices m n) (Y : GraphSample.Data m n p)
    (j : ℕ) (e : I) := (c j).eval (paths e) Y

def pay (c : ℕ → Program m n p) (q j : ℕ) (_ : I) := (c j).work + m*q

def work (c : ℕ → Program m n p) (q : ℕ) (xs : List (List (I × ℝ))) :=
  GraphSweep.scanWork (pay c q) 1 xs

theorem level_eq (paths : I → Matrices m n) (Y : GraphSample.Data m n p) (j : ℕ)
    (init : ℝ × ℝ) (us : List (I × ℝ)) :
    level (generate m n p j) paths Y init us =
      GraphSweep.scanLevel m j (call (generate m n p) paths Y) init us := by
  induction us with
  | nil => rfl
  | cons a us ih =>
    rw [level,GraphSweep.scanLevel,ih]
    simp only [call,generate,clock_eval,penalty_eval]
    rfl

theorem scan_eq (paths : I → Matrices m n) (Y : GraphSample.Data m n p) (j : ℕ)
    (xs : List (List (I × ℝ))) :
    scan (generate m n p) paths Y j xs =
      GraphSweep.scan m (call (generate m n p) paths Y) j xs := by
  induction xs generalizing j with
  | nil => rfl
  | cons us xs ih => rw [scan,GraphSweep.scan,ih,level_eq]

variable [NeZero ℓ]

theorem eval_eq (F : Classes ℓ) (u : GraphPacket.Input ℓ m n p K B₂) (j : ℕ)
    (Z : Matrices m n)
    (hp : ∀ r, Z r = (u.scale F r,Path.normalized (u.raw F r))) :
    (generate m n p j).eval Z u.Y =
      if u.good F then some (u.value F j) else none := by
  have h : (usable Z = true) ↔ u.good F := by
    simp only [usable_eq,hp,GraphPacket.Input.good]
  rw [Program.eval,if_congr h rfl rfl]
  suffices he : (generate m n p j).value Z u.Y = u.value F j by rw [he]
  have hs : ∀ r, (Z r).2.IsSymm := by
    intro r
    rw [hp]
    exact Path.normalized_symm (GraphPacket.raw_symm F _ _)
  rw [value_eq _ _ _ hs]
  unfold GraphPacket.Input.value GraphApprox.value Replicate.score
  simp only [hp,entries_operator]
  rfl

variable [NeZero m]

theorem evaluates (S : Setup F B₁) (g : Given) (a : CandidateNet.Info)
    (Y : GraphSample.Data m n p) (b : BitPosterior.Bits m n) (z : GraphPacket.Seeds m n K B₂)
    (paths : Triple ℓ → Matrices m n) (q : ℕ)
    (hp : ∀ e r, let u := GraphPacket.Input.mk Y b z e
                 paths e r = (u.scale F r,Path.normalized (u.raw F r)))
    (hj : 4^searchHorizon n ≤ n) :
    GraphSweep.Evaluates S B₂ g a (fun i => Path.Color.bitDraws (z i))
      (BitPosterior.complete F (Y,b)) (call (generate m n p) paths Y)
      (pay (generate m n p) q) (cap m n p + m*q) := by
  intro j h e _
  have hle := (Nat.pow_le_pow_right (by decide : 0 < 4) (mem_Icc.mp h).2).trans hj
  exact ⟨eval_eq F ⟨Y,b,z,e⟩ j (paths e) (hp e),Nat.add_le_add_right (packet_bound m p hle) _⟩

/-- An exact ordered scan, including the rejection branch, the penalty
subtractions, and the original tie rule. The inputs to each call are the
computed scales and normalized matrices, plus the observed feature entries. -/
theorem correct (S : Setup F B₁) (g : Given) (a : CandidateNet.Info)
    (Y : GraphSample.Data m n p) (b : BitPosterior.Bits m n) (z : GraphPacket.Seeds m n K B₂)
    (paths : Triple ℓ → Matrices m n) (q : ℕ)
    (hp : ∀ e r, let u := GraphPacket.Input.mk Y b z e
                 paths e r = (u.scale F r,Path.normalized (u.raw F r)))
    (hn : 0 < n) (hj : 4^searchHorizon n ≤ n) :
    let c := generate m n p
    let xs := GraphSweep.rows S g a (Y.1 0)
    Safe c paths Y ∧ (scan c paths Y 1 xs).2 =
      GraphSweep.estimate S B₂ g a (fun i => Path.Color.bitDraws (z i))
        (BitPosterior.complete F (Y,b)) ∧ work c q xs ≤ budget F m n p q := by
  intro c xs
  let obs := BitPosterior.complete F (Y,b)
  let colors := fun i => Path.Color.bitDraws (z i)
  refine ⟨fun j e => generated_safe j (paths e) Y,?_,?_⟩
  · dsimp only [c]
    rw [scan_eq, GraphSweep.scan_eq m 1
      (fun e => decide (GraphApprox.usable F B₂ colors obs.1 e))
      (GraphApprox.value F B₂ colors obs.1) obs.2]
    · rfl
    · intro v _
      simp only [decide_eq_true_eq]
      exact eval_eq F ⟨Y,b,z,v.2.1⟩ v.1 _ (hp v.2.1)
  · have hl (k : ℕ) (x : Work.Args ℓ) :
        (Work.canonicalSweep n (F.weak/2) F.strong B₁ g k x).length = k := by
      induction k generalizing x with
      | zero => rfl
      | succ k ih => rw [Work.canonicalSweep,List.length_cons,ih]
    have hx : xs.length = searchHorizon n := hl _ _
    have hpay (v : ℕ × Work.Packet ℓ) (hv : v ∈ GraphSweep.tag 1 xs) :
        pay c q v.1 v.2.1 ≤ cap m n p + m*q := by
      obtain ⟨j,hj',he,_⟩ := (GraphSweep.mem_tag _ _ v.1 v.2).mp hv
      have hv' : v.1 ≤ searchHorizon n := by omega
      have hle := (Nat.pow_le_pow_right (by decide : 0 < 4) hv').trans hj
      exact Nat.add_le_add_right (packet_bound m p hle) _
    exact (GraphSweep.scan_bound hpay).trans (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ (UniformCandidate.rows_size S g hn a (Y.1 0))) _)

end GraphClustering.UniformPacket
end
