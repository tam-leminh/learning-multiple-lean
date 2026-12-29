module

public import CycleDiagClosed
public import CycleDiagRemoveSplit

/-! On two traces the all-unbroken test is equivalent to the test on
the first trace alone. Summing the coordinate labels gives the signed
comparison variance, with the replicate constraint still in force. -/

@[expose] public section
open Finset
open scoped Classical
namespace GraphClustering.Cycle.Diag
noncomputable section

variable {ι κ σ I : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [Nonempty ι] [Nonempty κ] [DecidableEq σ]

theorem removed_pair (M : ℕ) (A : Bool → Coordinate ι κ) (s : Bool → σ) :
    total M false A s (fun k f => ∀ i, ¬ ∃ x c, Break k f c ⟨i,x⟩) =
      if s false = s true then Coordinate.comparison M (A false) (A true) else 0 := by
  rw [← total_unbroken]
  unfold total
  refine sum_congr rfl fun k _ => sum_congr rfl fun f _ => ?_
  split_ifs with h h' h'
  · rfl
  · exact False.elim (h' ⟨h.1,h.2.1,h.2.2 false⟩)
  · apply False.elim ∘ h
    refine ⟨h'.1,h'.2.1,?_⟩
    intro i
    cases i
    · exact h'.2.2
    · exact (bool_unbroken h'.1 h'.2.2).2.1
  · rfl

theorem Remove.labelled_pair [Fintype I] (M : ℕ) (A : I → Coordinate ι κ)
    (s : I → σ) (b : I → ℝ) :
    Remove.labelled Bool M A s b = Multi.comparisonVar M A s b := by
  rw [Remove.labelled, Multi.comparisonVar, replicateForm,
    ← Equiv.sum_comp (Equiv.boolArrowEquivProd I).symm, Fintype.sum_prod_type]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  rw [removed_pair, Fintype.prod_bool]
  change b v * b u * (if s u = s v then Coordinate.comparison M (A u) (A v) else 0) = _
  split <;> ring

end
end GraphClustering.Cycle.Diag
