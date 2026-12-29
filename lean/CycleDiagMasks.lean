module

public import CycleDiagMasksBase
public import CycleDiagRemove

/-! Appendix P. Sum out all complete pairs in the complement of the
broken traces, before taking any absolute values. -/

@[expose] public section
noncomputable section
namespace GraphClustering.Cycle.Diag
open Finset

variable {ι κ I σ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [Nonempty ι] [Nonempty κ] [Fintype I] [DecidableEq σ]

theorem Masks.factor {τ : Type} [Fintype τ] [DecidableEq τ] (S : Finset τ)
    (M : ℕ) (A : I → Coordinate ι κ) (s : I → σ) (b : I → ℝ) :
    (∑ labels : τ → I, (∏ i, b (labels i)) *
      total M false (A ∘ labels) (s ∘ labels) (Masks.test S)) =
      labelled S M false A s b *
        Multi.removed (Multi.comparisonVar M A s b) (Fintype.card τ) S.card := by
  have hl (i : ↥S) : Masks.split S (.inl i) ∈ S := i.property
  have hr (i : {j // j ∉ S}) : Masks.split S (.inr i) ∉ S := i.property
  have h := total_sep_labels M A s b (Masks.split S) (fun i => i ∈ S)
  simp only [hl, hr, iff_true, iff_false] at h
  rw [removed_sum] at h
  have hc : Fintype.card {i // i ∉ S} = Fintype.card τ - S.card := by
    rw [Fintype.card_subtype_compl (fun i => i ∈ S), Fintype.card_coe]
  simp only [hc, Multi.removed, Nat.sub_zero] at h
  exact h

/-- The empty subset gives the full comparison moment. Every other
subset records exactly the traces left after all complete pairs are
removed. The identity includes odd moments and the zeroth moment. -/
theorem wickSum_residual [Fintype σ] (h M : ℕ) (A : I → Coordinate ι κ)
    (s : I → σ) (b : I → ℝ) :
    Multi.wickSum h M A s b false =
      Multi.removed (Multi.comparisonVar M A s b) h 0 +
      ∑ S ∈ (univ : Finset (Fin h)).powerset.erase ∅,
        labelled S M false A s b * Multi.removed (Multi.comparisonVar M A s b) h S.card := by
  rw [wickSum_masks]
  simp only [Masks.factor, Fintype.card_fin]
  rw [← add_sum_erase _ _ (show ∅ ∈ (univ : Finset (Fin h)).powerset by simp),
    labelled_empty, one_mul, card_empty]

end GraphClustering.Cycle.Diag
end
