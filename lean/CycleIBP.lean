module

public import CycleMean
public import CycleSmoothDeriv

/-! Appendix P, (65). Integrating by parts under the standard Gaussian
measure and under the finite product law of all noise entries. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory

namespace GraphClustering.Cycle

private lemma pdfIntegrable {f : ℝ → ℝ} (hf : Integrable f (gaussianReal 0 1)) :
    Integrable (fun x => gaussianPDFReal 0 1 x * f x) := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero] at hf
  simpa only [toReal_gaussianPDF, smul_eq_mul] using
    (integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)).mp hf

private lemma standard_density_deriv (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-x * gaussianPDFReal 0 1 x) x := by
  rw [gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one, sub_zero]
  have h := (((((hasDerivAt_id' x).fun_pow 2).fun_neg).div_const 2).exp).const_mul
    (Real.sqrt (2 * Real.pi))⁻¹
  convert h using 1
  ring

/-- Integrability of the three terms suffices to make the boundary
contribution vanish. No pointwise bounds at infinity are needed. -/
theorem gaussianReal_ibp {f f' : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (f' x) x)
    (hf : Integrable f (gaussianReal 0 1)) (hx : Integrable (fun x => x * f x) (gaussianReal 0 1))
    (hf' : Integrable f' (gaussianReal 0 1)) :
    (∫ x, x * f x ∂gaussianReal 0 1) = ∫ x, f' x ∂gaussianReal 0 1 := by
  have hneg : (fun x => -x * gaussianPDFReal 0 1 x) * f =
      -(fun x => gaussianPDFReal 0 1 x * (x * f x)) := by
    funext x
    simp only [Pi.mul_apply, Pi.neg_apply]
    ring
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := gaussianPDFReal 0 1) (u' := fun x => -x * gaussianPDFReal 0 1 x)
    (v := f) (v' := f') (fun x _ => standard_density_deriv x) (fun x _ => hd x)
    (pdfIntegrable hf') (by rw [hneg]; exact (pdfIntegrable hx).neg) (pdfIntegrable hf)
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul]
  rw [h]
  simp only [neg_mul, integral_neg, neg_neg]
  exact integral_congr_ae (ae_of_all _ fun x => by ring)

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- Replacing a single coordinate by an independent standard normal leaves
the joint law unchanged. This lets us take sections without choosing an
ordering of the other coordinates. -/
private theorem refresh_coordinate (i : σ) :
    MeasurePreserving (fun p : (σ → ℝ) × ℝ => Function.update p.1 i p.2)
      ((noise σ).prod (gaussianReal 0 1)) (noise σ) := by
  have hm : Measurable (fun p : (σ → ℝ) × ℝ => Function.update p.1 i p.2) :=
    measurable_update'
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have hpre : (fun p : (σ → ℝ) × ℝ => Function.update p.1 i p.2) ⁻¹' Set.univ.pi s =
      (Set.univ.pi (Function.update s i Set.univ)) ×ˢ s i := by
    ext ⟨z,t⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun j => ?_, by simpa only [Function.update_self] using h i⟩
      by_cases hj : j = i
      · simp [hj]
      · simpa only [Function.update_of_ne hj] using h j
    · rintro ⟨h,h'⟩ j
      by_cases hj : j = i
      · simpa only [hj, Function.update_self]
      · simpa only [Function.update_of_ne hj] using h j
  rw [hpre, Measure.prod_prod, noise, Measure.pi_pi,
    ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Function.update_self,
    measure_univ, mul_one, ← Finset.prod_erase_mul _ (fun j => gaussianReal 0 1 (s j))
      (Finset.mem_univ i)]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

private theorem integral_refresh (i : σ) {f : (σ → ℝ) → ℝ} (hf : Integrable f (noise σ)) :
    (∫ z, f z ∂noise σ) = ∫ z, ∫ t, f (Function.update z i t) ∂gaussianReal 0 1 ∂noise σ := by
  have : IsProbabilityMeasure (noise σ) := by unfold noise; infer_instance
  have h := refresh_coordinate i
  have hi := (h.integrable_comp hf.aestronglyMeasurable).mpr hf
  refine Eq.trans ?_ (integral_prod _ hi)
  have hm := hf.aestronglyMeasurable
  rw [← h.map_eq] at hm
  have he := integral_map h.measurable.aemeasurable hm
  rw [h.map_eq] at he
  exact he

/-- Coordinatewise Gaussian integration by parts in a finite product. -/
theorem noise_ibp (i : σ) {f f' : (σ → ℝ) → ℝ}
    (hd : ∀ z t, HasDerivAt (fun x => f (Function.update z i x)) (f' (Function.update z i t)) t)
    (hf : Integrable f (noise σ)) (hx : Integrable (fun z => z i * f z) (noise σ))
    (hf' : Integrable f' (noise σ)) :
    (∫ z, z i * f z ∂noise σ) = ∫ z, f' z ∂noise σ := by
  have : IsProbabilityMeasure (noise σ) := by unfold noise; infer_instance
  have h := refresh_coordinate i
  rw [integral_refresh i hx, integral_refresh i hf']
  refine integral_congr_ae ?_
  filter_upwards [((h.integrable_comp hf.aestronglyMeasurable).mpr hf).prod_right_ae,
    ((h.integrable_comp hx.aestronglyMeasurable).mpr hx).prod_right_ae,
    ((h.integrable_comp hf'.aestronglyMeasurable).mpr hf').prod_right_ae] with z h₁ h₂ h₃
  simp only [Function.comp_apply, Function.update_self] at h₁ h₂ h₃ ⊢
  exact gaussianReal_ibp (hd z) h₁ h₂ h₃

/-- The Fréchet derivative on a coordinate vector is the ordinary
derivative of the corresponding one-coordinate slice. -/
theorem hasDerivAt_coord {f : (σ → ℝ) → ℝ} (hf : Differentiable ℝ f) (i : σ)
    (z : σ → ℝ) (t : ℝ) :
    HasDerivAt (fun x => f (Function.update z i x)) (coordDeriv i f (Function.update z i t)) t := by
  have hlin := (ContinuousLinearMap.single ℝ (fun _ : σ => ℝ) i).hasDerivAt (x := t)
  rw [ContinuousLinearMap.single_apply] at hlin
  have hs : HasDerivAt (Function.update z i) (Pi.single i (1:ℝ)) t := by
    convert hlin.const_add (Function.update z i 0) using 1
    funext x j
    by_cases hji : j = i
    · simp [hji]
    · simp [Function.update_of_ne hji, Pi.single_eq_of_ne hji]
  exact (hf (Function.update z i t)).hasFDerivAt.comp_hasDerivAt t hs

theorem noise_ibp_coord (i : σ) {f : (σ → ℝ) → ℝ} (hd : Differentiable ℝ f)
    (hf : Integrable f (noise σ)) (hx : Integrable (fun z => z i * f z) (noise σ))
    (hf' : Integrable (coordDeriv i f) (noise σ)) :
    (∫ z, z i * f z ∂noise σ) = ∫ z, coordDeriv i f z ∂noise σ :=
  noise_ibp i (hasDerivAt_coord hd i) hf hx hf'

end GraphClustering.Cycle
end
