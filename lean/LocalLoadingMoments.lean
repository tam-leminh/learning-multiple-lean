module

public import LocalLoadingDefs

@[expose] public section
noncomputable section
open Finset MeasureTheory GraphClustering.Degree GraphClustering.PairTest
open scoped Classical

namespace GraphClustering.LocalLaw

variable {ℓ n : ℕ}

variable {η : Param ℓ} {e : Triple ℓ} {b : Fin ℓ → Measure ℝ} {δ R τ B : ℝ}

/-- The covariance used to separate the profile coordinates is the covariance
of the normalized degree parameter and the loading in the generative law. -/
theorem Moments.covariance_eq (hb : Moments η e b) :
    covariance η e = (∑ i, η.1 i * (η.2 i / mean η) * (∫ t, t ∂b i)) - 1 := by
  rw [covariance, Finset.sum_div]
  congr 1
  exact sum_congr rfl fun i _ => by rw [hb.2.1]; ring

variable [∀ i, IsProbabilityMeasure (b i)]

private theorem loading_bounds (hb : Moments η e b) (i : Fin ℓ) :
    0 ≤ e.1 i ∧ e.1 i ≤ 4 ∧ 0 ≤ e.2.1 i ∧ e.2.1 i ≤ 2 ∧
      e.2.1 i ^ 2 ≤ e.1 i ∧ e.1 i ≤ 2 * e.2.1 i := by
  have hroot : ∀ᵐ t ∂b i, 0 ≤ Real.sqrt t ∧ Real.sqrt t ≤ 2 ∧ (Real.sqrt t)^2 = t := by
    filter_upwards [hb.1 i] with t ht
    exact ⟨Real.sqrt_nonneg _, (Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [ht.2]⟩),
      Real.sq_sqrt ht.1⟩
  have hi : Integrable (fun t : ℝ => t) (b i) := by
    refine Integrable.of_bound measurable_id.aestronglyMeasurable 4 ?_
    filter_upwards [hb.1 i] with t ht
    simp only [Real.norm_eq_abs, abs_of_nonneg ht.1]
    linarith [ht.2]
  have hs : Integrable Real.sqrt (b i) := by
    refine Integrable.of_bound (Real.continuous_sqrt.measurable.aestronglyMeasurable) 2 ?_
    filter_upwards [hroot] with t ht
    simpa only [Real.norm_eq_abs, abs_of_nonneg ht.1] using ht.2.1
  rw [← hb.2.1 i, ← hb.2.2.1 i]
  refine ⟨integral_nonneg_of_ae ((hb.1 i).mono fun _ ht => ht.1), ?_,
    integral_nonneg fun _ => Real.sqrt_nonneg _, ?_, ?_, ?_⟩
  · simpa using integral_mono_ae hi (integrable_const (μ := b i) (4:ℝ))
      ((hb.1 i).mono fun _ ht => ht.2.trans (by norm_num : (2:ℝ) ≤ 4))
  · simpa using integral_mono_ae hs (integrable_const (μ := b i) (2:ℝ))
      (hroot.mono fun _ ht => ht.2.1)
  · let r := ∫ t, Real.sqrt t ∂b i
    have h : (∫ t, 2 * r * Real.sqrt t ∂b i) ≤ ∫ t, t + r^2 ∂b i := by
      refine integral_mono_ae (hs.const_mul _) (hi.add (integrable_const _)) ?_
      filter_upwards [hroot] with t ht
      change 2 * r * Real.sqrt t ≤ t + r^2
      nlinarith [ht.2.2, sq_nonneg (Real.sqrt t - r)]
    rw [integral_const_mul, integral_add hi (integrable_const _), integral_const,
      probReal_univ, one_smul] at h
    change 2 * r * r ≤ _ at h
    change r ^ 2 ≤ _
    linarith
  · rw [← integral_const_mul]
    refine integral_mono_ae hi (hs.const_mul _) ?_
    filter_upwards [hroot] with t ht
    change t ≤ 2 * Real.sqrt t
    nlinarith [ht.1, ht.2.1, ht.2.2]

/-- Compact loading support and its first two root moments give all
the profile restrictions, including the lower bound on the mean root. -/
theorem Moments.admissible (hb : Moments η e b)
    (hδ : 0 < δ) (hη : InBox δ R η) (ht : |e.2.2| ≤ τ)
    (hB : cg η * e.2.2 ^ 2 ≤ B) : Admissible η τ B e := by
  have h := loading_bounds hb
  refine ⟨fun i => (h i).1, fun i => (h i).2.1, fun i => (h i).2.2.1,
    fun i => (h i).2.2.2.1, fun i => (h i).2.2.2.2.1, hb.2.2.2, ?_, ht, hB⟩
  have hu : (∑ i, η.1 i * e.1 i) ≤ 2 * ∑ i, η.1 i * e.2.1 i := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h i).2.2.2.2.2 (hδ.le.trans (hη.weight i))
  linarith [hb.2.2.2]

end GraphClustering.LocalLaw
end
