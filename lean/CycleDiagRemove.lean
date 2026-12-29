module

public import CycleDiagRemoveRecurrence
public import CycleDiagSep

/-! Appendix P, Step 4. Exact signed contribution of every complete-pair
diagram. Pair orientations and coordinate labels are summed before the
absolute value is taken. -/

@[expose] public section
open Finset
open scoped Classical
namespace GraphClustering.Cycle.Diag
noncomputable section

variable {ι κ σ I : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [Fintype I]

/-- Removing a prescribed pair factors out the two-label sum, without
restricting which coordinates use the same noise replicate. -/
theorem Remove.factor {τ : Type} [Fintype τ] [DecidableEq τ] (i : τ)
    (j : Remove.Partner i) (M : ℕ) (A : I → Coordinate ι κ) (s : I → σ) (b : I → ℝ) :
    (∑ labels : τ → I, (∏ u, b (labels u)) *
      total M false (A ∘ labels) (s ∘ labels) (fun k f =>
        Remove.separates i j k f ∧ ∀ v, ¬ ∃ x c, Break k f c ⟨v,x⟩)) =
      Remove.labelled Bool M A s b * Remove.labelled (Remove.Rest i j) M A s b := by
  simpa only [Remove.labelled, Remove.separates, iff_false] using
    total_sep_labels M A s b (Remove.splitPair i j) (fun _ => False)

/-- Each possible pairing contributes one power of the comparison
variance per pair. The empty family contributes one and odd orders vanish. -/
theorem removed_sum [Nonempty ι] [Nonempty κ] [DecidableEq σ]
    (τ : Type) [Fintype τ] [DecidableEq τ] (M : ℕ) (A : I → Coordinate ι κ)
    (s : I → σ) (b : I → ℝ) :
    (∑ labels : τ → I, (∏ i, b (labels i)) *
      total M false (A ∘ labels) (s ∘ labels) (fun k f => ∀ i, ¬ ∃ x c, Break k f c ⟨i,x⟩)) =
      Multi.removed (Multi.comparisonVar M A s b) (Fintype.card τ) 0 :=
  Remove.of_factor M A s b (fun i j => Remove.factor i j M A s b) _ τ rfl

end
end GraphClustering.Cycle.Diag
