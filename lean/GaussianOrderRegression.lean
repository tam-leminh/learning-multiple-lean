module

public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Independence.Integration

/-! A scalar Gaussian regression inequality. Orthogonality to one coordinate
keeps that coordinate fixed when the other coordinates shift monotonically. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory
open scoped Classical ENNReal Topology ProbabilityTheory
namespace GraphClustering.GaussianOrder

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω}
variable {D : Ω → ℝ} {Z : Ω → ι → ℝ} {f : (ι → ℝ) → ℝ} {B : ℝ}

theorem coordinate_law (hZ : HasGaussianLaw Z μ) (i : ι) :
    HasGaussianLaw (fun ω => Z ω i) μ :=
  hZ.map_fun (ContinuousLinearMap.proj (R := ℝ) i)

theorem residual_indep (h : HasGaussianLaw (fun ω => (D ω, Z ω)) μ)
    (r : ι → ℝ) (hr : ∀ j, cov[D, fun ω => Z ω j; μ] = r j * cov[D, D; μ]) :
    IndepFun D (fun ω j => Z ω j - r j * D ω) μ := by
  have := h.isProbabilityMeasure
  let L := ContinuousLinearMap.fst ℝ ℝ (ι → ℝ)
  let R := ContinuousLinearMap.snd ℝ ℝ (ι → ℝ)
  let M : ℝ × (ι → ℝ) →L[ℝ] (ι → ℝ) :=
    R - ContinuousLinearMap.pi (fun j => r j • L)
  have hg : HasGaussianLaw (fun ω => ((fun _ : Unit => D ω),
      (fun j => Z ω j - r j * D ω))) μ :=
    h.map_fun ((ContinuousLinearMap.pi (fun _ : Unit => L)).prod M)
  have hc (j : ι) : cov[D, fun ω => Z ω j - r j * D ω; μ] = 0 := by
    have he := covariance_sub_right h.fst.memLp_two (coordinate_law h.snd j).memLp_two
      (h.fst.memLp_two.const_mul (r j))
    rw [covariance_const_mul_right, hr, sub_self] at he
    exact he
  have hi := HasGaussianLaw.indepFun_of_covariance_eval
    (X := fun _ : Unit => D) (Y := fun j ω => Z ω j - r j * D ω) hg (fun _ j => hc j)
  exact hi.comp (measurable_pi_apply ()) measurable_id

theorem integrable_weight (hD : Integrable D μ) (hZ : AEMeasurable Z μ)
    (hf : Continuous f) (hb : ∀ z, |f z| ≤ B) :
    Integrable (fun ω => D ω * f (Z ω)) μ :=
  hD.mul_bdd (hf.measurable.comp_aemeasurable hZ).aestronglyMeasurable
    (c := B) (.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hb _)

/-- Regression on the scalar D suffices, including the case of zero variance. -/
theorem regression (h : HasGaussianLaw (fun ω => (D ω, Z ω)) μ)
    (hd : (∫ ω, D ω ∂μ) = 0) (i : ι)
    (hi : cov[D, fun ω => Z ω i; μ] = 0)
    (hc : ∀ j, 0 ≤ cov[D, fun ω => Z ω j; μ])
    (hf : Continuous f) (hb : ∀ z, |f z| ≤ B)
    (hm : ∀ x y : ι → ℝ, x ≤ y → x i = y i → f x ≤ f y) :
    0 ≤ ∫ ω, D ω * f (Z ω) ∂μ := by
  have := h.isProbabilityMeasure
  have hd₂ := h.fst.memLp_two
  have hpos : 0 ≤ cov[D,D; μ] := (covariance_self h.fst.aemeasurable).symm ▸ variance_nonneg _ _
  rcases hpos.eq_or_lt with hv | hv
  · rw [covariance_eq_sub hd₂ hd₂, hd, zero_mul, sub_zero] at hv
    have he := (integral_eq_zero_iff_of_nonneg (fun ω => mul_self_nonneg (D ω))
      (hd₂.integrable_mul hd₂)).mp hv.symm
    refine integral_nonneg_of_ae ?_
    filter_upwards [he] with ω hω
    change D ω * D ω = 0 at hω
    simp [mul_self_eq_zero.mp hω]
  let r (j : ι) := cov[D, fun ω => Z ω j; μ] / cov[D,D; μ]
  have hr (j) : 0 ≤ r j := div_nonneg (hc j) hv.le
  have hr₀ : r i = 0 := by simp [r, hi]
  have hi' := residual_indep h r fun j => (div_mul_cancel₀ _ hv.ne').symm
  let R (ω : Ω) (j : ι) := Z ω j - r j * D ω
  have hR : AEMeasurable R μ := AEMeasurable.of_eval fun j =>
    (coordinate_law h.snd j).aemeasurable.sub (aemeasurable_const.mul h.fst.aemeasurable)
  have hInd : IndepFun D (fun ω => f (R ω)) μ := hi'.comp measurable_id hf.measurable
  have he : (∫ ω, D ω * f (R ω) ∂μ) = 0 := by
    rw [hInd.integral_fun_mul_eq_mul_integral h.fst.integrable.aestronglyMeasurable
      (hf.measurable.comp_aemeasurable hR).aestronglyMeasurable, hd, zero_mul]
  refine he.symm.le.trans (integral_mono (integrable_weight h.fst.integrable hR hf hb)
    (integrable_weight h.fst.integrable h.snd.aemeasurable hf hb) ?_)
  intro ω
  have heq : R ω i = Z ω i := by simp [R, hr₀]
  rcases le_total 0 (D ω) with hω | hω
  · exact mul_le_mul_of_nonneg_left (hm _ _
      (fun j => sub_le_self _ (mul_nonneg (hr j) hω)) heq) hω
  exact mul_le_mul_of_nonpos_left (hm _ _
    (fun j => le_sub_iff_add_le.mpr (add_le_of_nonpos_right
      (mul_nonpos_of_nonneg_of_nonpos (hr j) hω))) heq.symm) hω

end GraphClustering.GaussianOrder
end
