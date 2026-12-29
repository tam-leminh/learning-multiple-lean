module

public import GraphBitPosterior

/-! Stability of two categorical samples based on the same finite word.
For each threshold, a disagreement can only occur in the interval between
the two cumulative probabilities, extended by one cell on the right. -/

@[expose] public section
noncomputable section
open Finset MeasureTheory
open scoped ENNReal Classical
namespace GraphClustering.UniformWalk.Rate

open GraphSample
open GraphSample.BitPosterior (words N point cell_close cell_preserving)
variable {ℓ : ℕ} {p q : Fin ℓ → ℝ} {ε : ℝ}

private theorem prefix_error (hε : 0 ≤ ε) (hc : ∀ i, |p i - q i| ≤ ε) (i : Fin ℓ) :
    |right p i - right q i| ≤ (ℓ:ℝ) * ε := by
  rw [right,right,← sum_sub_distrib]
  calc
    _ ≤ ∑ j ∈ Iic i, |p j - q j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ Iic i, ε := sum_le_sum fun j _ => hc j
    _ ≤ ∑ _ : Fin ℓ, ε :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => hε)
    _ = _ := by simp

private def band (m : ℕ) (x y : ℝ) := Set.Ico (min x y) (max x y + 1 / (N m:ℝ))

variable [NeZero ℓ]

/-- A common finite uniform seed couples two perturbed probability rows.
Zero entries are allowed and the precision need not depend on a graph size. -/
theorem word_error (m : ℕ)
    (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1)
    (hq : ∀ i, 0 ≤ q i) (hv : ∑ i, q i = 1)
    (hε : 0 ≤ ε) (hc : ∀ i, |p i - q i| ≤ ε) :
    words m {z | sample p (point z) ≠ sample q (point z)} ≤
      ENNReal.ofReal ((ℓ:ℝ) * (1 / (N m:ℝ) + ℓ * ε)) := by
  let A := {z : BitPosterior.Word m | sample p (point z) ≠ sample q (point z)}
  have hA : MeasurableSet A := (Set.to_countable A).measurableSet
  have sub : (BitPosterior.cell m ⁻¹' A) ∩ Set.Ico 0 1 ⊆ ⋃ i, band m (right p i) (right q i) := by
    intro u hu
    have hx := cell_close m hu.2
    have hs : point (BitPosterior.cell m u) ∈ Set.Ico (0:ℝ) 1 :=
      ⟨sum_nonneg fun j _ => BitPosterior.q_nonneg m j, hx.1.trans_lt hu.2.2⟩
    obtain ⟨i,hi⟩ := strip_cover ht hs
    obtain ⟨j,hj⟩ := strip_cover hv hs
    refine Set.mem_iUnion.mpr ?_
    rcases lt_trichotomy i j with h|h|h
    · exact ⟨i,(min_le_right _ _).trans ((right_le_left hq h).trans (hj.1.trans hx.1)),
        hx.2.trans (add_lt_add_of_lt_of_le (hi.2.trans_le (le_max_left _ _)) le_rfl)⟩
    · subst j
      exact (hu.1 ((sample_eq hp hi).trans (sample_eq hq hj).symm)).elim
    · exact ⟨j,(min_le_left _ _).trans ((right_le_left hp h).trans (hi.1.trans hx.1)),
        hx.2.trans (add_lt_add_of_lt_of_le (hj.2.trans_le (le_max_right _ _)) le_rfl)⟩
  change words m A ≤ _
  rw [← (cell_preserving m).measure_preimage hA.nullMeasurableSet,unit,
    Measure.restrict_apply ((cell_preserving m).measurable hA)]
  refine (measure_mono sub).trans ((measure_iUnion_fintype_le ..).trans ?_)
  calc
    _ ≤ ∑ _ : Fin ℓ, ENNReal.ofReal (1 / (N m:ℝ) + ℓ * ε) := by
      refine sum_le_sum fun i _ => ?_
      rw [band,Real.volume_Ico,add_comm,add_sub_assoc,max_sub_min_eq_abs,abs_sub_comm]
      exact ENNReal.ofReal_le_ofReal (add_le_add le_rfl (prefix_error hε hc i))
    _ = _ := by rw [ENNReal.ofReal_mul (by positivity)]; simp

end GraphClustering.UniformWalk.Rate
end
