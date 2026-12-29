module

public import PressureOriginalLogBase

/-! Appendix R, Lean Lemma 25, Step 4. Quadratic control of the log integral
and its derivative on the loading interval. The factor cosh(h)^k
relates the original field parametrization to the pairing polynomial. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Filter MeasureTheory Real
namespace GraphClustering.Pressure.Original

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]

private theorem cosh_signed (k : ℕ) (h b z y : ℝ) :
    cosh (k*h+b*z*y) = signed k (tanh h) b z y * cosh h ^ k := by
  have hp := cosh_pos h
  have h₁ : (1+tanh h)*cosh h = exp h := by
    rw [Real.tanh_eq_sinh_div_cosh,add_mul,one_mul,div_mul_cancel₀ _ hp.ne',Real.cosh_add_sinh]
  have h₂ : (1-tanh h)*cosh h = exp (-h) := by
    rw [Real.tanh_eq_sinh_div_cosh,sub_mul,one_mul,div_mul_cancel₀ _ hp.ne',Real.cosh_sub_sinh]
  rw [Real.cosh_eq,neg_add,Real.exp_add,Real.exp_add,← mul_neg,Real.exp_natCast_mul,
    Real.exp_natCast_mul,← h₁,← h₂,mul_pow,mul_pow,signed]
  ring

theorem logCosh_site (hs : supported ν) (k : ℕ) (h b z : ℝ) :
    logCosh ν k h b z = log (site ν k (tanh h) b z) + k * log (cosh h) := by
  have he : (∫ y, cosh (k*h+b*z*y) ∂ν) = site ν k (tanh h) b z * cosh h ^ k := by
    rw [site,← integral_mul_const]
    exact integral_congr_ae (ae_of_all _ (cosh_signed k h b z))
  have hpos := zero_lt_one.trans_le (cosh_integral_one hs k h b z)
  rw [he] at hpos
  rw [logCosh,he,Real.log_mul (left_ne_zero_of_mul hpos.ne') (right_ne_zero_of_mul hpos.ne'),
    Real.log_pow]

private theorem scale_cost (k : ℕ) (h b : ℝ) :
    (k*h)^2 + 5*b^2 ≤ 8*(h^2+b^2)*scale k := by
  unfold scale
  linarith only [sq_nonneg h,sq_nonneg b,sq_nonneg (k*h),sq_nonneg (k*b)]

private theorem slope_cost (k : ℕ) (h b : ℝ) {z y : ℝ} (hz : z ∈ Set.Icc (0:ℝ) (√2))
    (hy : y ∈ Set.Icc (0:ℝ) (√2)) :
    |sinh (k*h+b*z*y)*(b*y)| ≤ (8*(h^2+b^2)*scale k) * cosh (k*h+b*z*y) := by
  let r := k*h+b*z*y
  have hp := cosh_pos r
  have hs : |sinh r| ≤ |r| * cosh r := by
    have he := PairCount.Original.abs_tanh_le r
    rw [Real.tanh_eq_sinh_div_cosh,abs_div,abs_of_pos hp] at he
    exact (div_le_iff₀ hp).mp he
  have hzy : z*y ≤ 2 :=
    (mul_le_mul hz.2 hy.2 hy.1 (sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt (by norm_num))
  have hy' : y ≤ 2 := hy.2.trans (by norm_num [Real.sqrt_le_iff])
  have hr : |r| ≤ |k*h| + |b| * 2 := by
    refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
    rw [mul_assoc, abs_mul, abs_of_nonneg (mul_nonneg hz.1 hy.1)]
    exact mul_le_mul_of_nonneg_left hzy (abs_nonneg b)
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_right hs (abs_nonneg _)).trans ?_
  rw [mul_right_comm]
  apply mul_le_mul_of_nonneg_right _ hp.le
  have hb : |b*y| ≤ |b| * 2 := by
    rw [abs_mul,abs_of_nonneg hy.1]
    exact mul_le_mul_of_nonneg_left hy' (abs_nonneg b)
  refine (mul_le_mul hr hb (abs_nonneg _) (by positivity)).trans (le_trans ?_ (scale_cost k h b))
  nlinarith only [sq_nonneg (|k*h| - |b|),sq_abs (k*h),sq_abs b]

theorem logCosh_deriv_bound (hs : supported ν) (k : ℕ) (h b : ℝ)
    {z : ℝ} (hz : z ∈ Set.Icc (0:ℝ) (√2)) :
    |deriv (logCosh ν k h b) z| ≤ 8*(h^2+b^2)*scale k := by
  have hp := zero_lt_one.trans_le (cosh_integral_one hs k h b z)
  rw [(logCosh_slope hs k h b z).deriv,abs_div,abs_of_pos hp,div_le_iff₀ hp,
    ← integral_const_mul,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_ae
    (loading_integrable hs (by fun_prop)) (loading_integrable hs (by fun_prop)) ?_)
  filter_upwards [hs] with y hy
  rw [Real.norm_eq_abs]
  exact slope_cost k h b hz hy

theorem logCosh_zero_bound (hs : supported ν) (k : ℕ) (h b : ℝ) :
    |logCosh ν k h b 0| ≤ 8*(h^2+b^2)*scale k := by
  have hp := cosh_integral_one hs k h b 0
  rw [logCosh,abs_of_nonneg (Real.log_nonneg hp)]
  simp only [mul_zero,zero_mul,add_zero,integral_const,probReal_univ,one_smul]
  have he : cosh (k*h) ≤ exp ((k*h)^2/2) := by
    have hu := series_even (a := 1) (abs_nonneg (k*h)) (show (0:ℝ) ≤ (k*h)^2/2 by positivity)
      (by rw [sq_abs]; linarith [sq_nonneg (k*h)]) (by rw [sq_abs,one_mul])
    rwa [Real.cosh_abs,one_mul,add_sub_cancel] at hu
  have hl := Real.log_le_log (cosh_pos _) he
  rw [Real.log_exp] at hl
  exact hl.trans (le_trans (by linarith [sq_nonneg (k*h),sq_nonneg b]) (scale_cost k h b))

end GraphClustering.Pressure.Original
end
