module

public import CyclePair
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Positivity

/-! Match a nonempty subset of the slots injectively to the other trace.
At least one of the traces must have an unmatched position. -/

@[expose] public section
namespace GraphClustering.Cycle
noncomputable section

variable {k l : ℕ}

def partialMatch (s : Finset (Slot k)) (f : Slot k → Slot l) : Prop :=
  s.Nonempty ∧ Set.InjOn f s ∧ (s.card < 2*k ∨ s.card < 2*l)

instance (s : Finset (Slot k)) (f : Slot k → Slot l) : Decidable (partialMatch s f) :=
  Classical.propDecidable _

/-- A bound independent of the number of different matrix entries. -/
def shiftConstant (k l : ℕ) : ℝ :=
  2^(2*k) * (2^(2*k) * (2*(l : ℝ))^(2*k))

theorem shiftConstant_nonneg (k l : ℕ) : 0 ≤ shiftConstant k l := by
  unfold shiftConstant
  positivity

end
end GraphClustering.Cycle
