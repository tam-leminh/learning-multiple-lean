module

public import Horizon
public import Shells
public import Mathlib.MeasureTheory.Measure.Real

/-!
An alternative for the residual scores in Appendix J, Lean Lemma 9, Step 1.
The hypothesis below is (59) for h Nⱼ under the pure noise law, with
v₀ = 1 + h² tⱼ. It must be available before imposing the score restrictions.
-/

@[expose] public section
open MeasureTheory Real Filter
open scoped Topology
namespace GraphClustering
noncomputable section

def exclusionBound (C h ζ L : ℝ) : ℝ :=
  C * exp (1/2 - h * L) / (1 - exp (-h * ζ * log 2 / 2))

theorem exclusionBound_tendsto_zero (C ζ : ℝ) {h : ℝ} (hh : 0 < h) :
    Tendsto (exclusionBound C h ζ) atTop (𝓝 0) := by
  have ht : Tendsto (fun L : ℝ => h * L) atTop atTop :=
    tendsto_id.const_mul_atTop hh
  have hlim := ((Real.tendsto_exp_neg_atTop_nhds_zero.comp ht).const_mul
    (C * exp (1 / 2))).div_const
    (1 - exp (-h * ζ * log 2 / 2))
  rw [mul_zero, zero_div] at hlim
  refine hlim.congr' ?_
  filter_upwards with L
  simp only [Function.comp_apply, exclusionBound, sub_eq_add_neg, exp_add, mul_assoc]

/-- A uniform bound for all horizons. No independence between scores is needed. -/
theorem score_exclusion_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (N : ℕ → Ω → ℝ) (m J : ℕ)
    {C h ζ L : ℝ} (hC : 0 ≤ C) (hh : 0 < h) (hz : 0 < ζ) (hm : h * m ≤ ζ)
    (htail : ∀ j ∈ Finset.Icc 1 J,
      μ.real {o | h * (L + ζ * shellScale j) ≤ h * N j o} ≤
        C * exp ((1 + h^2 * cycleTime m j) / 2 - h * (L + ζ * shellScale j))) :
    μ.real {o | ∃ j ∈ Finset.Icc 1 J, L + ζ * shellScale j < N j o} ≤
      exclusionBound C h ζ L := by
  let A (j : ℕ) := {o | h * (L + ζ * shellScale j) ≤ h * N j o}
  let r := exp (-h * ζ * log 2 / 2)
  let a := C * exp (1/2 - h * L)
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hr : r < 1 := by
    apply exp_lt_one_iff.mpr
    rw [neg_mul, neg_mul, neg_div]
    exact neg_neg_of_pos (by positivity)
  have ha : 0 ≤ a := mul_nonneg hC (exp_pos _).le
  have hr0 : 0 ≤ r := (exp_pos _).le
  calc
    _ ≤ μ.real (⋃ j ∈ Finset.Icc 1 J, A j) := by
      refine measureReal_mono ?_ (measure_ne_top μ _)
      rintro o ⟨j, hj, ho⟩
      exact Set.mem_iUnion₂.mpr ⟨j, hj, mul_le_mul_of_nonneg_left ho.le hh.le⟩
    _ ≤ ∑ j ∈ Finset.Icc 1 J, μ.real (A j) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ j ∈ Finset.Icc 1 J, a * r ^ j := by
      apply Finset.sum_le_sum
      intro j hj
      refine (htail j hj).trans ?_
      unfold a r
      rw [mul_assoc, ← Real.exp_natCast_mul, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ hC
      apply exp_le_exp.mpr
      have hs : 0 ≤ shellScale j := mul_nonneg (Nat.cast_nonneg j) hl.le
      have h1 := mul_le_mul_of_nonneg_left (cycleTime_bounds m j).2 (sq_nonneg h)
      have h2 := mul_le_mul_of_nonneg_right hm (mul_nonneg hh.le hs)
      unfold shellScale at *
      linarith only [h1, h2]
    _ ≤ ∑ j ∈ Finset.range (J+1), a * r ^ j := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro j hj
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hj).2)
      · exact fun _ _ _ => mul_nonneg ha (pow_nonneg hr0 _)
    _ ≤ a / (1-r) := by
      rw [← Finset.mul_sum, le_div_iff₀ (sub_pos.mpr hr), mul_assoc, geom_sum_mul_neg]
      exact mul_le_of_le_one_right ha (sub_le_self _ (pow_nonneg hr0 _))

/-- Choose the threshold intercept before the sample size. The tail assumption
is required only through (1 + h ζ / 6) log n, independently of the intercept. -/
theorem eventual_score_exclusion {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (N : ∀ n, ℕ → Ω n → ℝ) (m : ℕ) (J : ℕ → ℕ)
    {C h ζ : ℝ} (hC : 0 ≤ C) (hh : 0 < h) (hz : 0 < ζ) (hm : h * m ≤ ζ)
    (hJ : ∀ᶠ n in atTop, shellScale (J n) ≤ log n / 6)
    (htail : ∀ᶠ n in atTop, ∀ j ∈ Finset.Icc 1 (J n), ∀ y : ℝ,
      0 ≤ y → y ≤ (1 + h * ζ / 6) * log n →
      (μ n).real {o | y ≤ h * N n j o} ≤ C * exp ((1 + h^2 * cycleTime m j) / 2 - y))
    {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ᶠ n in atTop,
      (μ n).real {o | ∃ j ∈ Finset.Icc 1 (J n), L + ζ * shellScale j < N n j o} < ξ := by
  obtain ⟨L, hL, hbound⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    ((exclusionBound_tendsto_zero C ζ hh).eventually (gt_mem_nhds hξ))).exists
  refine ⟨L, hL, ?_⟩
  have hlog : Tendsto (fun n : ℕ => log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hJ, htail, hlog.eventually (eventually_ge_atTop (h * L))]
    with n hj ht hn
  apply lt_of_le_of_lt _ hbound
  apply score_exclusion_le (μ n) (N n) m (J n) hC hh hz hm
  intro j hj'
  have h₂ : 0 ≤ log 2 := log_nonneg (by norm_num)
  have hs : shellScale j ≤ log n / 6 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.mem_Icc.mp hj').2) h₂).trans hj
  apply ht j hj'
  · have hs0 : 0 ≤ shellScale j := mul_nonneg (Nat.cast_nonneg j) h₂
    have : 0 < L := zero_lt_one.trans_le hL
    positivity
  · linarith only [hn, mul_le_mul_of_nonneg_left hs (mul_pos hh hz).le]

end
end GraphClustering
