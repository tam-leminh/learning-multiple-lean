module

public import PressureOriginalIntegralError
public import PressureOriginalMuDiff

/-! Step 6 of Lemma 25. The lower slope estimate controls the field integral uniformly in the angle. -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Real
open scoped ENNReal Topology Classical
namespace GraphClustering.Pressure.Original

variable {μ : ℝ → ℝ} {γ R d : ℝ} {n : ℕ}

variable {w c : ℕ → ℝ} {a C L x y b : ℝ}


theorem field_error_integral (hR : 0 ≤ R) (hμ : ContinuousOn μ (Set.Icc 0 R))
    (h₀ : μ 0 = 0) (hd : 0 < d)
    (hs : ∀ ⦃u v : ℝ⦄, 0 ≤ u → u ≤ v → v ≤ R → d * (v - u) ≤ μ v - μ u)
    (hγ : 0 < γ) (hC : 0 ≤ C) (hsize : 2 * lossScale C d ≤ γ * √n) (hn : 0 < n)
    (hb : n*b^2 ≤ L) (E : ℝ) {f : ℝ → ℝ} (hi : IntegrableOn f (Set.Icc (-R) R))
    (hf : ∀ h ∈ Set.Icc (-R) R, f h ≤ exp (E + C*√n*(h^2+b^2) - γ*n*(b - μ |h|)^2)) :
    √n * (∫ h in Set.Icc (-R) R, f h) ≤
      exp (E + lossScale C d * L / √n) * (2 * √(π / ((γ/2)*d^2))) := by
  let A := exp (E + lossScale C d * L / √n)
  let g (h : ℝ) := exp (-(γ/2)*n*(b - μ |h|)^2)
  have hpoint (h : ℝ) (hh : h ∈ Set.Icc (-R) R) : f h ≤ A * g h := by
    have hx := hs le_rfl (abs_nonneg h) (abs_le.mpr hh)
    rw [h₀,sub_zero,sub_zero] at hx
    have ha := field_absorb hd hC hx hsize hn hb
    refine (hf h hh).trans ?_
    unfold A g
    rw [← exp_add]
    exact exp_le_exp.mpr ((sub_le_sub (add_le_add le_rfl ha) le_rfl).trans_eq (by ring))
  have hig : IntegrableOn g (Set.Icc (-R) R) := field_integrable hμ (γ/2) b n
  have he := setIntegral_mono_on hi (hig.const_mul A) measurableSet_Icc hpoint
  rw [integral_const_mul] at he
  refine (mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg _)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (field_integral hR hμ hd hs (half_pos hγ) n b) (exp_pos _).le

namespace Law

variable (H : Law w c a)
include H

theorem gaussian_integral_of_rate (hR : 0 ≤ R) (hd : 0 < d) (hr : d ≤ lowerRate w c a R)
    (hγ : 0 < γ) (n : ℕ) (β : ℝ) :
    √n * (∫ h in Set.Icc (-R) R, exp (-γ*n*(|β| - mu w c a |h|)^2)) ≤
      2 * √(π / (γ*d^2)) := by
  refine field_integral hR (H.mu_continuous.mono (fun _ hh => hh.1)) hd ?_ hγ n |β|
  intro x y hx hxy hy
  exact (mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr hxy)).trans (H.slope_lower hx hxy hy)

theorem gaussian_integral (hR : 0 ≤ R) (hγ : 0 < γ) (n : ℕ) (β : ℝ) :
    √n * (∫ h in Set.Icc (-R) R, exp (-γ*n*(|β| - mu w c a |h|)^2)) ≤
      2 * √(π / (γ * lowerRate w c a R ^ 2)) :=
  H.gaussian_integral_of_rate hR (H.lowerRate_pos R) le_rfl hγ n β

theorem gaussian_lintegral_of_rate (hR : 0 ≤ R) (hd : 0 < d) (hr : d ≤ lowerRate w c a R)
    (hγ : 0 < γ) (n : ℕ) (β : ℝ) :
    ENNReal.ofReal (√n) *
      (∫⁻ h in Set.Icc (-R) R, ENNReal.ofReal (exp (-γ*n*(|β| - mu w c a |h|)^2))) ≤
      ENNReal.ofReal (2 * √(π / (γ*d^2))) := by
  refine field_lintegral hR (H.mu_continuous.mono (fun _ hh => hh.1)) hd ?_ hγ n |β|
  intro x y hx hxy hy
  exact (mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr hxy)).trans (H.slope_lower hx hxy hy)

theorem gaussian_lintegral (hR : 0 ≤ R) (hγ : 0 < γ) (n : ℕ) (β : ℝ) :
    ENNReal.ofReal (√n) *
      (∫⁻ h in Set.Icc (-R) R, ENNReal.ofReal (exp (-γ*n*(|β| - mu w c a |h|)^2))) ≤
      ENNReal.ofReal (2 * √(π / (γ * lowerRate w c a R ^ 2))) :=
  H.gaussian_lintegral_of_rate hR (H.lowerRate_pos R) le_rfl hγ n β

theorem error_integral (hR : 0 ≤ R) (hd : 0 < d) (hr : d ≤ lowerRate w c a R)
    (hγ : 0 < γ) (hC : 0 ≤ C) (hsize : 2 * lossScale C d ≤ γ * √n) (hn : 0 < n)
    (hb : n*b^2 ≤ L) (E : ℝ) {f : ℝ → ℝ} (hi : IntegrableOn f (Set.Icc (-R) R))
    (hf : ∀ h ∈ Set.Icc (-R) R,
      f h ≤ exp (E + C*√n*(h^2+b^2) - γ*n*(|b| - mu w c a |h|)^2)) :
    √n * (∫ h in Set.Icc (-R) R, f h) ≤
      exp (E + lossScale C d * L / √n) * (2 * √(π / ((γ/2)*d^2))) := by
  refine field_error_integral (b := |b|) hR (H.mu_continuous.mono (fun _ hh => hh.1))
    H.mu_zero hd ?_ hγ hC hsize hn (by simpa only [sq_abs] using hb) E hi
    (by simpa only [sq_abs] using hf)
  intro x y hx hxy hy
  exact (mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr hxy)).trans (H.slope_lower hx hxy hy)

theorem error_lintegral (hR : 0 ≤ R) (hd : 0 < d) (hr : d ≤ lowerRate w c a R)
    (hγ : 0 < γ) (hC : 0 ≤ C) (hsize : 2 * lossScale C d ≤ γ * √n) (hn : 0 < n)
    (hb : n*b^2 ≤ L) (E : ℝ) {f : ℝ → ℝ≥0∞}
    (hf : ∀ h ∈ Set.Icc (-R) R, f h ≤ ENNReal.ofReal
      (exp (E + C*√n*(h^2+b^2) - γ*n*(|b| - mu w c a |h|)^2))) :
    ENNReal.ofReal (√n) * (∫⁻ h in Set.Icc (-R) R, f h) ≤
      ENNReal.ofReal (exp (E + lossScale C d * L / √n)) *
        ENNReal.ofReal (2 * √(π / ((γ/2)*d^2))) := by
  refine field_error_lintegral (b := |b|) hR (H.mu_continuous.mono (fun _ hh => hh.1))
    H.mu_zero hd ?_ hγ hC hsize hn (by simpa only [sq_abs] using hb) E
    (by simpa only [sq_abs] using hf)
  intro x y hx hxy hy
  exact (mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr hxy)).trans (H.slope_lower hx hxy hy)

end Law

end GraphClustering.Pressure.Original
end
