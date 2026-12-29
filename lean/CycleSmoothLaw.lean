module

public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
Appendix P, Lean Lemma 22(iii). Two representations of independent Gaussian
smoothing on a finite set of coordinates.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace GraphClustering.Cycle
noncomputable section

variable {ι : Type*} [Fintype ι]

/-- Independent standard Gaussian coordinates. -/
abbrev smoothNoise (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi fun _ => gaussianReal 0 1

/-- The law of X + ηD under the independent product of the law of X
and the standard Gaussian law of D. -/
def smoothLaw (μ : Measure (ι → ℝ)) (η : ℝ) : Measure (ι → ℝ) :=
  (μ.prod (smoothNoise ι)).map fun p => p.1 + η • p.2

instance smoothLaw_prob (μ : Measure (ι → ℝ)) [IsProbabilityMeasure μ] (η : ℝ) :
    IsProbabilityMeasure (smoothLaw μ η) := by
  unfold smoothLaw
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

/-- The product density with mean x and common coordinate variance η². -/
def smoothDensity (η : ℝ) (x y : ι → ℝ) : ℝ :=
  ∏ i, gaussianPDFReal (x i) ⟨η ^ 2, sq_nonneg _⟩ (y i)

/-- The Gaussian convolution of an indicator. -/
def smoothTest (η : ℝ) (s : Set (ι → ℝ)) (x : ι → ℝ) : ℝ :=
  ∫ y in s, smoothDensity η x y

private theorem density_nonneg (η : ℝ) (x y : ι → ℝ) : 0 ≤ smoothDensity η x y :=
  Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _

private theorem density_measurable (η : ℝ) (x : ι → ℝ) :
    Measurable (fun y => ENNReal.ofReal (smoothDensity η x y)) := by
  unfold smoothDensity gaussianPDFReal
  fun_prop

private theorem shiftedNoise_eq {η : ℝ} (hη : 0 < η) (x : ι → ℝ) :
    (smoothNoise ι).map (fun z => x + η • z) =
      volume.withDensity (fun y => ENNReal.ofReal (smoothDensity η x y)) := by
  let v : ℝ≥0 := ⟨η ^ 2, sq_nonneg _⟩
  have hv : v ≠ 0 := NNReal.coe_ne_zero.mp (pow_ne_zero 2 hη.ne')
  have hcoord (i : ι) :
      (gaussianReal 0 1).map (fun z => x i + η * z) = gaussianReal (x i) v := by
    rw [show (fun z => x i + η * z) = (x i + ·) ∘ (η * ·) from rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
      gaussianReal_map_const_add, mul_zero, zero_add, mul_one]
    rfl
  rw [show (fun z => x + η • z) = (fun z i => x i + η * z i) from rfl,
    smoothNoise, Measure.pi_map_pi (f := fun i z => x i + η * z) (fun i => by fun_prop)]
  simp_rw [hcoord]
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← ofReal_integral_eq_lintegral_ofReal]
  · change ENNReal.ofReal (∫ y in Set.univ.pi s, ∏ i, gaussianPDFReal (x i) v (y i)
        ∂Measure.pi fun _ => (volume : Measure ℝ)) = _
    rw [Measure.restrict_pi_pi, integral_fintype_prod_eq_prod (E := fun _ => ℝ)
      (fun i => gaussianPDFReal (x i) v),
      ENNReal.ofReal_prod_of_nonneg (fun _ _ =>
        integral_nonneg fun _ => gaussianPDFReal_nonneg _ _ _)]
    exact Finset.prod_congr rfl fun i _ => (gaussianReal_apply_eq_integral _ hv _).symm
  · exact (Integrable.fintype_prod (μ := fun _ => (volume : Measure ℝ))
      (f := fun i => gaussianPDFReal (x i) v) (fun i => integrable_gaussianPDFReal _ _)).integrableOn
  · exact ae_of_all _ (density_nonneg η x)

/-- The change of variables for the convolution and its derivative integrals. -/
theorem smoothDensity_integral {η : ℝ} (hη : 0 < η) (x : ι → ℝ)
    {s : Set (ι → ℝ)} (hs : MeasurableSet s) {g : (ι → ℝ) → ℝ} (hg : Measurable g) :
    (∫ y in s, smoothDensity η x y * g y) =
      ∫ z, s.indicator g (x + η • z) ∂smoothNoise ι := by
  rw [← integral_map (φ := fun z => x + η • z) (f := s.indicator g)
    (by fun_prop) (hg.indicator hs).aestronglyMeasurable, integral_indicator hs,
    shiftedNoise_eq hη, setIntegral_withDensity_eq_setIntegral_toReal_smul
      (density_measurable η x) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) _ hs]
  simp only [ENNReal.toReal_ofReal (density_nonneg η x _), smul_eq_mul]

private theorem smoothTest_eq {η : ℝ} (hη : 0 < η) (x : ι → ℝ)
    {s : Set (ι → ℝ)} (hs : MeasurableSet s) :
    smoothTest η s x = ∫ z, s.indicator 1 (x + η • z) ∂smoothNoise ι := by
  simpa only [smoothTest, Pi.one_apply, mul_one] using
    smoothDensity_integral hη x hs (g := 1) (by fun_prop)

theorem smoothTest_abs_le_one {η : ℝ} (hη : 0 < η) (x : ι → ℝ)
    {s : Set (ι → ℝ)} (hs : MeasurableSet s) : |smoothTest η s x| ≤ 1 := by
  rw [smoothTest_eq hη x hs, ← integral_map (φ := fun z => x + η • z) (f := s.indicator 1)
    (by fun_prop) (by fun_prop), integral_indicator_one hs, abs_of_nonneg measureReal_nonneg]
  have : IsProbabilityMeasure ((smoothNoise ι).map fun z => x + η • z) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  exact measureReal_le_one

/-- The smoothed probability of any Borel set is the expectation of its smoothed test. -/
theorem smoothLaw_real (μ : Measure (ι → ℝ)) [IsProbabilityMeasure μ]
    {η : ℝ} (hη : 0 < η) {s : Set (ι → ℝ)} (hs : MeasurableSet s) :
    (smoothLaw μ η).real s = ∫ x, smoothTest η s x ∂μ := by
  let f : (ι → ℝ) × (ι → ℝ) → (ι → ℝ) := fun p => p.1 + η • p.2
  have hf : Measurable f := by unfold f; fun_prop
  have hi : Integrable (s.indicator (1 : (ι → ℝ) → ℝ)) (smoothLaw μ η) :=
    (integrable_const 1).indicator hs
  rw [← integral_indicator_one hs, smoothLaw, integral_map hf.aemeasurable hi.1,
    integral_prod (fun p => s.indicator 1 (f p)) (hi.comp_measurable hf)]
  exact integral_congr_ae (ae_of_all _ fun x => (smoothTest_eq hη x hs).symm)

end
end GraphClustering.Cycle
