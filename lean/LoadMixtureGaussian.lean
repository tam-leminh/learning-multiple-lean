module

public import LoadTensorBase
public import LoadFisherGap

/-! Real-valued Gaussian mixtures against an arbitrary finite direction law. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory GraphClustering.Degree GraphClustering.LocalLaw
open scoped Topology ENNReal RealInnerProductSpace Classical
namespace GraphClustering.LoadingPath

open ProbabilityTheory Probe Angular

variable {W I : Type} [MeasurableSpace W] [Fintype I]
variable {ρ : Measure W} [IsFiniteMeasure ρ] {m d : W → V I}

def gaussianMix (ρ : Measure W) (m : W → V I) (y : V I) : ℝ :=
  ∫ w, exp (⟪m w,y⟫ - ‖m w‖^2/2) ∂ρ

theorem gaussianMix_pos (ρ : Measure W) (m : W → V I) (y : V I) : 0 ≤ gaussianMix ρ m y :=
  integral_nonneg fun _ => (exp_pos _).le

theorem gaussianMix_enn (ρ : Measure W) [IsFiniteMeasure ρ] (hm : Measurable m) (y : V I) :
    ENNReal.ofReal (gaussianMix ρ m y) = ∫⁻ w, likelihood (m w) y ∂ρ := by
  have hi : Integrable (fun w => exp (⟪m w,y⟫ - ‖m w‖^2/2)) ρ := by
    refine (integrable_const (μ := ρ) (exp (‖y‖^2/2))).mono' ?_ (Eventually.of_forall fun w => ?_)
    · have hc : Continuous (fun z : V I => ⟪z,y⟫) := by fun_prop
      exact ((hc.measurable.comp hm).sub ((hm.norm.pow_const 2).div_const 2)).exp.aestronglyMeasurable
    rw [Real.norm_eq_abs,abs_of_pos (exp_pos _),exp_le_exp]
    have hn := sq_nonneg ‖m w - y‖
    rw [norm_sub_sq_real] at hn
    linarith
  exact ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => (exp_pos _).le)

theorem gaussianMix_meas (ρ : Measure W) [IsFiniteMeasure ρ] (hm : Measurable m) :
    Measurable (gaussianMix ρ m) := by
  have h : Measurable (fun r : V I × W => likelihood (m r.2) r.1) :=
    mlike (hm.comp measurable_snd) measurable_fst
  have h' := (h.lintegral_prod_right' (ν := ρ)).ennreal_toReal
  simp only [← gaussianMix_enn ρ hm, ENNReal.toReal_ofReal (gaussianMix_pos _ _ _)] at h'
  exact h'

theorem gaussianMix_test (ρ : Measure W) [IsFiniteMeasure ρ] (hm : Measurable m)
    {F : V I → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ y, ENNReal.ofReal (gaussianMix ρ m y) * F y ∂stdGaussian (V I)) =
      ∫⁻ w, ∫⁻ y, F (y + m w) ∂stdGaussian (V I) ∂ρ := by
  simp_rw [gaussianMix_enn ρ hm]
  have h (y : V I) : Measurable (fun w => likelihood (m w) y) := mlike hm measurable_const
  simp_rw [← lintegral_mul_const _ (h _)]
  have hg : Measurable (Function.uncurry (fun y w => likelihood (m w) y * F y)) :=
    (mlike (hm.comp measurable_snd) measurable_fst).mul (hF.comp measurable_fst)
  rw [lintegral_lintegral_swap hg.aemeasurable]
  exact lintegral_congr fun _ => Angular.shift _ hF

theorem integrable_of_mass {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ}
    (hf : Measurable f) (hp : ∀ z, 0 ≤ f z) {r : ℝ≥0∞} (hr : r ≠ ∞)
    (he : (∫⁻ z, ENNReal.ofReal (f z) ∂μ) = r) :
    Integrable f μ ∧ (∫ z, f z ∂μ) = r.toReal := by
  have hn : 0 ≤ᵐ[μ] f := Eventually.of_forall hp
  refine ⟨⟨hf.aestronglyMeasurable,?_⟩,?_⟩
  · rw [hasFiniteIntegral_iff_ofReal hn,he]
    exact hr.lt_top
  rw [integral_eq_lintegral_of_nonneg_ae hn hf.aestronglyMeasurable,he]

theorem gaussianMix_integral (ρ : Measure W) [IsFiniteMeasure ρ] (hm : Measurable m) :
    Integrable (gaussianMix ρ m) (stdGaussian (V I)) ∧
      (∫ y, gaussianMix ρ m y ∂stdGaussian (V I)) = ρ.real Set.univ := by
  apply integrable_of_mass (gaussianMix_meas ρ hm) (gaussianMix_pos _ _) (measure_ne_top ρ _)
  simpa using gaussianMix_test ρ hm (measurable_const (a := (1:ℝ≥0∞)))

theorem gaussianMix_pair (hm : Measurable m) (hd : Measurable d)
    (hI : Integrable (fun w : W × W => exp ⟪m w.1,d w.2⟫) (ρ.prod ρ)) :
    Integrable (fun y => gaussianMix ρ m y * gaussianMix ρ d y) (stdGaussian (V I)) ∧
    (∫ y, gaussianMix ρ m y * gaussianMix ρ d y ∂stdGaussian (V I)) =
      ∫ w, exp ⟪m w.1,d w.2⟫ ∂ρ.prod ρ := by
  let K := fun w : W × W => exp ⟪m w.1,d w.2⟫
  have hk : 0 ≤ ∫ w, K w ∂ρ.prod ρ := integral_nonneg fun _ => (exp_pos _).le
  rw [← ENNReal.toReal_ofReal hk]
  refine integrable_of_mass (f := fun y => gaussianMix ρ m y * gaussianMix ρ d y)
    ((gaussianMix_meas ρ hm).mul (gaussianMix_meas ρ hd))
    (fun y => mul_nonneg (gaussianMix_pos _ _ _) (gaussianMix_pos _ _ _))
    ENNReal.ofReal_ne_top ?_
  rw [ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun _ => (exp_pos _).le)]
  have hprod (y : V I) :
      ENNReal.ofReal (gaussianMix ρ m y * gaussianMix ρ d y) =
      ∫⁻ w, likelihood (m w.1) y * likelihood (d w.2) y ∂ρ.prod ρ := by
    rw [ENNReal.ofReal_mul (gaussianMix_pos _ _ _),gaussianMix_enn ρ hm,gaussianMix_enn ρ hd]
    exact (lintegral_prod_mul (mlike hm (measurable_const (a := y))).aemeasurable
      (mlike hd (measurable_const (a := y))).aemeasurable).symm
  simp_rw [hprod]
  have hg : Measurable (Function.uncurry (fun y : V I => fun w : W × W =>
      likelihood (m w.1) y * likelihood (d w.2) y)) :=
    (mlike (hm.comp measurable_snd.fst) measurable_fst).mul
      (mlike (hd.comp measurable_snd.snd) measurable_fst)
  rw [lintegral_lintegral_swap hg.aemeasurable]
  refine lintegral_congr fun w => ?_
  simpa using! Angular.kernel (m w.1) (d w.2) (measurable_const (a := (1:ℝ≥0∞)))

theorem gaussianMix_add (ρ σ : Measure W) [IsFiniteMeasure ρ] [IsFiniteMeasure σ]
    (hm : Measurable m) (y : V I) :
    gaussianMix (ρ+σ) m y = gaussianMix ρ m y + gaussianMix σ m y := by
  apply (ENNReal.ofReal_eq_ofReal_iff (gaussianMix_pos _ _ _)
    (add_nonneg (gaussianMix_pos _ _ _) (gaussianMix_pos _ _ _))).mp
  rw [ENNReal.ofReal_add (gaussianMix_pos _ _ _) (gaussianMix_pos _ _ _),
    gaussianMix_enn _ hm,gaussianMix_enn _ hm,gaussianMix_enn _ hm,lintegral_add_measure]

end GraphClustering.LoadingPath
end

