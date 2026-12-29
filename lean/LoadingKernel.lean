module

public import LoadingSeries
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! The conditional hyperbolic moments in Appendix R, Lean Lemma 24. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section

open MeasureTheory Set

namespace GraphClustering

noncomputable section

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

def loadingA (μ : Measure ℝ) (b x : ℝ) := ∫ y, Real.cosh (b * x * y) ∂μ

def loadingB (μ : Measure ℝ) (b x : ℝ) := ∫ y, Real.sinh (b * x * y) ∂μ

theorem loading_integrable (h : ∀ᵐ x ∂μ, x ∈ Icc (0 : ℝ) (Real.sqrt 2))
    {f : ℝ → ℝ} (hf : Continuous f) : Integrable f μ := by
  have hi : IntegrableOn f (Icc 0 (Real.sqrt 2)) μ :=
    hf.continuousOn.integrableOn_compact isCompact_Icc
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem h] at hi

/-- Integrate the pointwise power-series estimates against the second
draw. The fourth moment is at most twice the second moment. -/
theorem loading_kernel_bounds (h : ∀ᵐ x ∂μ, x ∈ Icc (0 : ℝ) (Real.sqrt 2))
    {b x : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1) (hx : x ∈ Icc (0 : ℝ) (Real.sqrt 2)) :
    let q := ∫ y, y ^ 2 ∂μ
    let r := ∫ y, y ∂μ
    let m := ∫ y, y ^ 3 ∂μ
    1 + b ^ 2 * x ^ 2 * q / 2 ≤ loadingA μ b x ∧
    loadingA μ b x ≤ 1 + b ^ 2 * x ^ 2 * q / 2 + b ^ 4 * x ^ 4 * (2 * q) / 20 ∧
    0 ≤ loadingB μ b x ∧
    loadingB μ b x ≤ b * x * r + 21 / 100 * b ^ 3 * x ^ 3 * m := by
  intro q r m
  have scale (y : ℝ) (hy : y ∈ Icc (0 : ℝ) (Real.sqrt 2)) : b * x * y ∈ Icc (0 : ℝ) 2 := by
    refine ⟨mul_nonneg (mul_nonneg hb hx.1) hy.1, ?_⟩
    calc
      _ ≤ Real.sqrt 2 * Real.sqrt 2 :=
        mul_le_mul ((mul_le_of_le_one_left hx.1 hb1).trans hx.2) hy.2 hy.1 (Real.sqrt_nonneg _)
      _ = 2 := Real.mul_self_sqrt (by norm_num)
  have ic : Integrable (fun y => Real.cosh (b * x * y)) μ :=
    loading_integrable h (by fun_prop)
  have is' : Integrable (fun y => Real.sinh (b * x * y)) μ :=
    loading_integrable h (by fun_prop)
  have i₂ : Integrable (fun y => y ^ 2) μ := loading_integrable h (by fun_prop)
  have aux (a : ℝ) : (∫ y, 1 + a * y ^ 2 ∂μ) = 1 + a * q := by
    rw [integral_add (integrable_const _) (i₂.const_mul _), integral_const_mul]
    simp [q]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show 1 + b ^ 2 * x ^ 2 * q / 2 = 1 + (b ^ 2 * x ^ 2 / 2) * q by ring, ← aux]
    apply integral_mono_ae (loading_integrable h (by fun_prop)) ic
    filter_upwards [h] with y hy
    linarith only [loading_cosh_lower (scale y hy).1]
  · rw [show 1 + b ^ 2 * x ^ 2 * q / 2 + b ^ 4 * x ^ 4 * (2 * q) / 20 =
        1 + (b ^ 2 * x ^ 2 / 2 + b ^ 4 * x ^ 4 / 10) * q by ring, ← aux]
    apply integral_mono_ae ic (loading_integrable h (by fun_prop))
    filter_upwards [h] with y hy
    have hy2 := (pow_le_pow_left₀ hy.1 hy.2 2).trans_eq (Real.sq_sqrt (by norm_num))
    have hy4 := mul_le_mul_of_nonneg_right hy2
      (show 0 ≤ b ^ 4 * x ^ 4 * y ^ 2 by positivity)
    linarith only [loading_cosh (scale y hy).1 (scale y hy).2, hy4]
  · apply integral_nonneg_of_ae
    filter_upwards [h] with y hy
    rw [Real.sinh_eq]
    exact div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_self (scale y hy).1)))
      (by norm_num)
  · have eq : (∫ y, b * x * y + (21 / 100 * b ^ 3 * x ^ 3) * y ^ 3 ∂μ) =
        b * x * r + 21 / 100 * b ^ 3 * x ^ 3 * m := by
      rw [integral_add (loading_integrable h (by fun_prop)) (loading_integrable h (by fun_prop)),
        integral_const_mul, integral_const_mul]
    rw [← eq]
    apply integral_mono_ae is' (loading_integrable h (by fun_prop))
    filter_upwards [h] with y hy
    linarith only [loading_sinh (scale y hy).1 (scale y hy).2]

end
end GraphClustering
