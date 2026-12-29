module

public import PairSignal
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Moments.Variance

/-! Appendix E, Case 2. A test acts on the observations. The information
used in the proof and the independent noise can both be unobserved. -/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology

namespace GraphClustering.PairTest

variable {O I Z : Type*} [MeasurableSpace O] [MeasurableSpace I] [MeasurableSpace Z]

/-- Both laws use this same normalization check and score on the data. -/
structure Rule (O : Type*) [MeasurableSpace O] where
  normalized : Set O
  measurable_normalized : MeasurableSet normalized
  score : O → ℝ
  measurable_score : Measurable score

/-- Choose law one on this event. A tie or failed normalization selects law two. -/
def Rule.accept (U : Rule O) (n : ℕ) : Set O :=
  U.normalized ∩ {o | testTime n / 2 < U.score o}

theorem Rule.measurable_accept (U : Rule O) (n : ℕ) : MeasurableSet (U.accept n) :=
  U.measurable_normalized.inter (measurableSet_lt measurable_const U.measurable_score)

/-- The first factor includes the graph, latent variables and auxiliary draws.
The event good is determined before drawing the second factor. -/
structure Law (O I Z : Type*) [MeasurableSpace O] [MeasurableSpace I] [MeasurableSpace Z] where
  info : Measure I
  noise : Measure Z
  prob_info : IsProbabilityMeasure info
  prob_noise : IsProbabilityMeasure noise
  observe : I × Z → O
  measurable_observe : Measurable observe
  good : Set I
  measurable_good : MeasurableSet good

def Law.observed (P : Law O I Z) : Measure O := (P.info.prod P.noise).map P.observe
def Law.failure (P : Law O I Z) : ℝ := P.info.real P.goodᶜ
def Law.score (P : Law O I Z) (U : Rule O) (i : I) (z : Z) := U.score (P.observe (i,z))

theorem Law.prob_observed (P : Law O I Z) : IsProbabilityMeasure P.observed := by
  let _ := P.prob_info
  let _ := P.prob_noise
  exact (Measure.isProbabilityMeasure_map_iff P.measurable_observe.aemeasurable).mpr
    inferInstance

/-- Integrate a conditional probability bound over the information. -/
theorem Law.prob_bound (P : Law O I Z) {A : Set O} (hA : MeasurableSet A)
    {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i ∈ P.good, P.noise.real {z | P.observe (i,z) ∈ A} ≤ b) :
    P.observed.real A ≤ P.failure + b := by
  let _ := P.prob_info
  let _ := P.prob_noise
  have hpre := P.measurable_observe hA
  have hbad : Integrable (P.goodᶜ.indicator (1 : I → ℝ)) P.info :=
    (integrable_const _).indicator P.measurable_good.compl
  calc
    _ = ∫ i, P.noise.real (Prod.mk i ⁻¹' (P.observe ⁻¹' A)) ∂P.info := by
      simp only [Law.observed, measureReal_def, Measure.map_apply P.measurable_observe hA,
        Measure.prod_apply hpre]
      exact (integral_toReal (measurable_measure_prodMk_left hpre).aemeasurable
        (ae_of_all _ fun _ => measure_lt_top _ _)).symm
    _ ≤ ∫ i, P.goodᶜ.indicator (1 : I → ℝ) i + b ∂P.info := by
      apply integral_mono (Measure.integrable_measure_prodMk_left hpre (measure_ne_top _ _))
        (hbad.add (integrable_const b))
      intro i
      change P.noise.real {z | P.observe (i,z) ∈ A} ≤ P.goodᶜ.indicator (1 : I → ℝ) i + b
      by_cases hi : i ∈ P.good
      · simpa only [Set.indicator_of_notMem (show i ∉ P.goodᶜ from not_not.mpr hi),
          zero_add] using h i hi
      · rw [Set.indicator_of_mem (show i ∈ P.goodᶜ from hi), Pi.one_apply]
        exact (measureReal_mono (Set.subset_univ _)).trans
          (by rw [probReal_univ]; exact le_add_of_nonneg_right hb)
    _ = _ := by
      rw [integral_add hbad (integrable_const b), integral_indicator_one P.measurable_good.compl,
        integral_const, probReal_univ, one_smul]
      rfl

/-- On the good information, every error entails a deviation of at least t_J/3.
The bound applies to either decision error. -/
theorem Law.error_bound (P : Law O I Z) (U : Rule O) {n : ℕ} (hn : 1 ≤ testTime n)
    {C : ℝ} (hC : 0 ≤ C) {A : Set O} (hA : MeasurableSet A)
    (h : ∀ i ∈ P.good,
      MemLp (P.score U i) 2 P.noise ∧
      variance (P.score U i) P.noise ≤ C * (testTime n + 1) ∧
      ∀ z, P.observe (i,z) ∈ A →
        testTime n / 3 ≤ |P.score U i z - ∫ w, P.score U i w ∂P.noise|) :
    P.observed.real A ≤ P.failure + 18 * C / testTime n := by
  let _ := P.prob_noise
  have ht : 0 < testTime n := zero_lt_one.trans_le hn
  apply P.prob_bound hA (by positivity)
  intro i hi
  obtain ⟨hlp, hv, herr⟩ := h i hi
  have hc : 0 < testTime n / 3 := by positivity
  refine (measureReal_mono (show {z | P.observe (i,z) ∈ A} ⊆
    {z | testTime n / 3 ≤ |P.score U i z - ∫ w, P.score U i w ∂P.noise|}
    from fun z hz => herr z hz)).trans ?_
  refine (ENNReal.toReal_le_of_le_ofReal
    (div_nonneg (variance_nonneg _ _) (sq_nonneg _))
    (meas_ge_le_variance_div_sq hlp hc)).trans ?_
  apply (div_le_div_of_nonneg_right hv (sq_nonneg _)).trans
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hn hC]

theorem error_tendsto_zero {a b : ℕ → ℝ} {C : ℝ} (ha : ∀ n, 0 ≤ a n)
    (hb : Tendsto b atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, a n ≤ b n + 18 * C / testTime n) :
    Tendsto a atTop (𝓝 0) := by
  have hlim := hb.add (testTime_tendsto.const_div_atTop (18 * C))
  rw [add_zero] at hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall ha) h

end GraphClustering.PairTest
end
