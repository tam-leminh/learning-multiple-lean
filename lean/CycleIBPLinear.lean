module

public import CycleIBP
public import CycleInterpolationBase

/-! Appendix P, Step 5. The Gaussian side of the interpolation is a
finite linear image of independent entries. It may have singular covariance. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset

namespace GraphClustering.Cycle

variable {σ ι : Type*} [Fintype σ] [Fintype ι]

private lemma int_coordinate (k : σ) :
    Integrable (fun z => z k) (noise σ) :=
  memLp_one_iff_integrable.mp ((memLp_id_gaussianReal' 1 (by simp)).comp_measurePreserving
    (measurePreserving_eval (fun _ : σ => gaussianReal 0 1) k))

omit [Fintype ι] in
theorem integrable_linear_noise (A : ι → σ → ℝ) (i : ι) :
    Integrable (fun z => ∑ k, A i k * z k) (noise σ) :=
  integrable_finsetSum _ fun k _ => (int_coordinate k).const_mul _

private def linearNoise (A : ι → σ → ℝ) : (σ → ℝ) →L[ℝ] (ι → ℝ) :=
  ContinuousLinearMap.pi fun j => ∑ k, A j k • ContinuousLinearMap.proj (R := ℝ) k

omit [Fintype ι] in
private lemma linearNoise_apply (A : ι → σ → ℝ) (z : σ → ℝ) (i : ι) :
    linearNoise A z i = ∑ k, A i k * z k := by
  simp [linearNoise]

omit [Fintype ι] in
theorem measurable_linear_noise (A : ι → σ → ℝ) :
    Measurable (fun (z : σ → ℝ) i => ∑ k, A i k * z k) := by
  apply Measurable.of_eval
  intro i
  apply Finset.measurable_fun_sum
  exact fun k _ => measurable_const.mul (measurable_pi_apply k)

variable [DecidableEq σ] [DecidableEq ι]

private lemma linearNoise_single (A : ι → σ → ℝ) (k : σ) :
    linearNoise A (Pi.single k 1) = ∑ j, A j k • (Pi.single j 1 : ι → ℝ) := by
  ext i
  rw [linearNoise_apply, Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [sum_eq_single k, sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne (Ne.symm hj)]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

private lemma linear_chain (A : ι → σ → ℝ) {ψ : (ι → ℝ) → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (k : σ) (z : σ → ℝ) :
    coordDeriv k (ψ ∘ linearNoise A) z =
      ∑ j, A j k * coordDeriv j ψ (linearNoise A z) := by
  unfold coordDeriv
  have h := (hψ.differentiable_one (linearNoise A z)).hasFDerivAt.comp z
    (linearNoise A).hasFDerivAt
  rw [h.fderiv, ContinuousLinearMap.comp_apply, linearNoise_single, map_sum]
  simp only [map_smul, smul_eq_mul]

omit [DecidableEq σ] in
theorem stein_linear (A : ι → σ → ℝ) :
    SteinIdentity (noise σ) (fun z i => ∑ k, A i k * z k)
      (fun i j _ => ∑ k, A i k * A j k) := by
  classical
  have he : (fun (z : σ → ℝ) i => ∑ k, A i k * z k) = linearNoise A := by
    funext z i
    exact (linearNoise_apply _ _ _).symm
  rw [he]
  rintro i ψ hψ ⟨L,hL⟩ ⟨B,hB⟩
  have : IsProbabilityMeasure (noise σ) := by unfold noise; infer_instance
  let g := ψ ∘ linearNoise A
  have hg : Differentiable ℝ g := hψ.differentiable_one.comp (linearNoise A).differentiable
  have hgi : Integrable g (noise σ) :=
    Integrable.of_bound hg.continuous.aestronglyMeasurable L
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hL _)
  have hx (k : σ) : Integrable (fun z => z k * g z) (noise σ) :=
    (int_coordinate k).mul_bdd hg.continuous.aestronglyMeasurable (c := L)
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hL _)
  have hd (j : ι) : Integrable (fun z => coordDeriv j ψ (linearNoise A z)) (noise σ) := by
    have hcont : Continuous (coordDeriv j ψ) :=
      ((hψ.fderiv_right (m := 0) (by simp)).clm_apply contDiff_const).continuous
    exact Integrable.of_bound (hcont.comp (linearNoise A).continuous).aestronglyMeasurable B
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hB j _)
  have hibp (k : σ) :
      (∫ z, z k * g z ∂noise σ) =
        ∑ j, A j k * (∫ z, coordDeriv j ψ (linearNoise A z) ∂noise σ) := by
    have hder : coordDeriv k g = fun z => ∑ j, A j k * coordDeriv j ψ (linearNoise A z) :=
      funext (linear_chain A hψ k)
    have hi : Integrable (coordDeriv k g) (noise σ) := by
      rw [hder]
      exact integrable_finsetSum _ (fun j _ => (hd j).const_mul _)
    rw [noise_ibp_coord k hg hgi (hx k) hi, hder,
      integral_finsetSum _ (fun j _ => (hd j).const_mul (A j k))]
    simp only [integral_const_mul]
  change (∫ z, linearNoise A z i * g z ∂noise σ) = _
  have hsum (z : σ → ℝ) : linearNoise A z i * g z = ∑ k, A i k * (z k * g z) := by
    rw [linearNoise_apply, sum_mul]; simp only [mul_assoc]
  simp_rw [hsum]
  rw [integral_finsetSum _ (fun k _ => (hx k).const_mul (A i k))]
  simp only [integral_const_mul, hibp]
  simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

end GraphClustering.Cycle
end
