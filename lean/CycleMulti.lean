module

public import CycleMultiCentered
public import CycleMultiPairs

/-! Exact centered trace moments of arbitrary finite order. The trace labels,
orders, matrices, shifts and replicate assignments may all differ. -/

@[expose] public section
open Finset MeasureTheory
namespace GraphClustering.Cycle.Multi
noncomputable section

variable {I R β : Type*} [Fintype I] [Fintype R] [Fintype β]
  [DecidableEq I] [DecidableEq R]

/-- One summand in the centered trace. -/
structure Atom (β R : Type*) where
  scalar : ℝ
  replicate : R
  counts : β → ℕ

def Atom.eval (a : Atom β R) (z : R → β → ℝ) : ℝ :=
  a.scalar * ∏ b, He (a.counts b) (z a.replicate b)

/-- Sum over the labelled pairings by the one-coordinate Wick recursion. -/
def contract (A : I → Atom β R) : ℝ :=
  (∏ i, (A i).scalar) * ∏ r, ∏ b,
    (crossCount (byEntry (fun i => (A i).replicate) (fun i => (A i).counts) r b) : ℝ)

omit [DecidableEq I] in
theorem integrable_atoms (A : I → Atom β R) :
    Integrable (fun z => ∏ i, (A i).eval z) (Measure.pi (fun _ : R => noise β)) := by
  simp only [Atom.eval, prod_mul_distrib]
  exact (integrable_replicates (fun i => (A i).replicate)
    (fun i => (A i).counts)).const_mul _

theorem integral_atoms (A : I → Atom β R) :
    (∫ z, ∏ i, (A i).eval z ∂Measure.pi (fun _ : R => noise β)) = contract A := by
  simp only [Atom.eval, prod_mul_distrib]
  rw [integral_const_mul, integral_replicates (fun i => (A i).replicate)
    (fun i => (A i).counts)]
  rfl

variable {T : I → Type*} [∀ i, Fintype (T i)]

theorem integral_expansion (A : (i : I) → T i → Atom β R)
    (f : I → (R → β → ℝ) → ℝ) (hf : ∀ i z, f i z = ∑ a, (A i a).eval z) :
    (∫ z, ∏ i, f i z ∂Measure.pi (fun _ : R => noise β)) =
      ∑ t : ∀ i, T i, contract (fun i => A i (t i)) := by
  have he (z) : (∏ i, f i z) = ∑ t : ∀ i, T i, ∏ i, (A i (t i)).eval z := by
    simp only [hf]
    exact Fintype.prod_sum (κ := T) (fun i a => (A i a).eval z)
  simp only [he]
  rw [integral_finsetSum _ (fun t _ => integrable_atoms (fun i => A i (t i)))]
  exact sum_congr rfl fun t _ => integral_atoms (fun i => A i (t i))

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def cycleAtom {k : ℕ} [NeZero k] {mixed : Bool} (r : R) (H : Matrix ι ι ℝ)
    (Y : Matrix ι κ ℝ) (a : Choice (ι × κ) k mixed) : Atom (ι × κ) R where
  scalar := coeff H Y a
  replicate := r
  counts := degree a.1 a.2.val

/-- Appendix P, Step 1. Every summand chooses one label assignment on
each trace and a nonempty set of noise positions. On a mixed trace this
set must also be proper. -/
theorem integral_multi_cycle (k : I → ℕ) [∀ i, NeZero (k i)]
    (s : I → R) (H : I → Matrix ι ι ℝ) (Y : I → Matrix ι κ ℝ) (mixed : I → Bool) :
    (∫ z, ∏ i, centeredCycle (k i) (H i) (Y i) (mixed i) (z (s i))
      ∂Measure.pi (fun _ : R => noise (ι × κ))) =
    ∑ a : ∀ i, Choice (ι × κ) (k i) (mixed i),
      contract (fun i => cycleAtom (s i) (H i) (Y i) (a i)) := by
  refine integral_expansion (T := fun i => Choice (ι × κ) (k i) (mixed i))
    (fun i => cycleAtom (s i) (H i) (Y i))
    (fun i z => centeredCycle (k i) (H i) (Y i) (mixed i) (z (s i))) ?_
  intro i z
  exact centeredCycle_sum _ _ _ _ _

omit [Fintype β] in
/-- A complete pair would use every position. Any one mixed summand has a
mean position which no pairing of its noise positions can cover. -/
theorem no_full_matching {k : ℕ} (a : Choice β k true) {J : Type*}
    (f : J → ↥a.2.val) : ¬ Function.Surjective (fun j => (f j).val) := by
  obtain ⟨i, hi⟩ := active_proper a.2.property
  intro hs
  obtain ⟨j, rfl⟩ := hs i
  exact hi (f j).property

end
end GraphClustering.Cycle.Multi
