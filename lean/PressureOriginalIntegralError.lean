module

public import PressureOriginalIntegralBase
public import PressureOriginalMuBase

/-! Absorb the empirical field error into half the negative square in Lemma 25. -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Real
open scoped ENNReal Topology Classical
namespace GraphClustering.Pressure.Original

variable {μ : ℝ → ℝ} {γ R d : ℝ} {n : ℕ}

variable {w c : ℕ → ℝ} {a C L x y b : ℝ}


theorem lowerRate_uniform {p q A B : ℝ} (hp : 0 < p) (hq : 0 < q) (hA : 0 < A)
    (h₁ : p ≤ w 1) (h₂ : q ≤ c 1) (ha : A ≤ a) (hb : a ≤ B) (R : ℝ) :
    p*q / cosh R^2 / (1+4/A)^2 / (B+4) ≤ lowerRate w c a R := by
  have ha' := hA.trans_le ha
  have hp' := hp.trans_le h₁
  have hq' := hq.trans_le h₂
  have hD : 1+4/a ≤ 1+4/A := by gcongr
  unfold lowerRate
  gcongr

def lossScale (C d : ℝ) := 2*C/d^2 + C

theorem lossScale_nonneg (hC : 0 ≤ C) (d : ℝ) : 0 ≤ lossScale C d := by
  unfold lossScale
  positivity

theorem lossScale_eventually (hγ : 0 < γ) (C d : ℝ) :
    ∀ᶠ n : ℕ in atTop, 2 * lossScale C d ≤ γ * √n := by
  filter_upwards [(Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (2 * lossScale C d / γ))] with n hn
  rw [mul_comm γ]
  exact (div_le_iff₀ hγ).mp hn

theorem lossScale_bound (hd : 0 < d) (hC : 0 ≤ C) (hx : d * |x| ≤ y) (b : ℝ) :
    C*(x^2+b^2) ≤ lossScale C d * ((b-y)^2+b^2) := by
  have hx' := pow_le_pow_left₀ (mul_nonneg hd.le (abs_nonneg x)) hx 2
  rw [mul_pow,sq_abs] at hx'
  have hh : x^2 ≤ (2*((b-y)^2+b^2))/d^2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [hx',sq_nonneg (2*b-y)]
  calc
    _ ≤ C*((2*((b-y)^2+b^2))/d^2+b^2) :=
      mul_le_mul_of_nonneg_left (add_le_add_left hh _) hC
    _ = lossScale C d * ((b-y)^2+b^2) - C*(b-y)^2 := by unfold lossScale; ring
    _ ≤ _ := sub_le_self _ (by positivity)

theorem field_absorb (hd : 0 < d) (hC : 0 ≤ C) (hx : d * |x| ≤ y)
    (hsize : 2 * lossScale C d ≤ γ * √n) (hn : 0 < n)
    (hb : n*b^2 ≤ L) :
    C*√n*(x^2+b^2) ≤ γ/2*n*(b-y)^2 + lossScale C d * L / √n := by
  have hr : 0 < √(n:ℝ) := by positivity
  have he := Real.sq_sqrt (show 0 ≤ (n:ℝ) by positivity)
  have h₁ : lossScale C d * √n ≤ γ/2*n := by
    calc
      _ ≤ (γ*√n/2) * √n := mul_le_mul_of_nonneg_right (by linarith only [hsize]) hr.le
      _ = _ := by
        conv_rhs => rw [← he]
        ring
  have h₂ : lossScale C d * √n * b^2 ≤ lossScale C d * L / √n := by
    rw [le_div_iff₀ hr]
    calc
      _ = lossScale C d * ((√n)^2*b^2) := by ring
      _ ≤ _ := by rw [he]; exact mul_le_mul_of_nonneg_left hb (lossScale_nonneg hC _)
  calc
    _ = C*(x^2+b^2) * √n := by ring
    _ ≤ lossScale C d * ((b-y)^2+b^2) * √n :=
      mul_le_mul_of_nonneg_right (lossScale_bound hd hC hx b) hr.le
    _ = lossScale C d * √n * (b-y)^2 + lossScale C d * √n * b^2 := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right h₁ (sq_nonneg _)) h₂

theorem field_error_lintegral (hR : 0 ≤ R) (hμ : ContinuousOn μ (Set.Icc 0 R))
    (h₀ : μ 0 = 0) (hd : 0 < d)
    (hs : ∀ ⦃u v : ℝ⦄, 0 ≤ u → u ≤ v → v ≤ R → d * (v - u) ≤ μ v - μ u)
    (hγ : 0 < γ) (hC : 0 ≤ C) (hsize : 2 * lossScale C d ≤ γ * √n) (hn : 0 < n)
    (hb : n*b^2 ≤ L) (E : ℝ) {f : ℝ → ℝ≥0∞}
    (hf : ∀ h ∈ Set.Icc (-R) R, f h ≤ ENNReal.ofReal
      (exp (E + C*√n*(h^2+b^2) - γ*n*(b - μ |h|)^2))) :
    ENNReal.ofReal (√n) * (∫⁻ h in Set.Icc (-R) R, f h) ≤
      ENNReal.ofReal (exp (E + lossScale C d * L / √n)) *
        ENNReal.ofReal (2 * √(π / ((γ/2)*d^2))) := by
  let A := ENNReal.ofReal (exp (E + lossScale C d * L / √n))
  let g (h : ℝ) := ENNReal.ofReal (exp (-(γ/2)*n*(b - μ |h|)^2))
  have hpoint (h : ℝ) (hh : h ∈ Set.Icc (-R) R) : f h ≤ A * g h := by
    have hx := hs le_rfl (abs_nonneg h) (abs_le.mpr hh)
    rw [h₀,sub_zero,sub_zero] at hx
    have ha := field_absorb hd hC hx hsize hn hb
    refine (hf h hh).trans ?_
    unfold A g
    rw [← ENNReal.ofReal_mul (exp_pos _).le,← exp_add]
    refine ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_)
    exact (sub_le_sub (add_le_add le_rfl ha) le_rfl).trans_eq (by ring)
  have he : (∫⁻ h in Set.Icc (-R) R, f h) ≤ A * ∫⁻ h in Set.Icc (-R) R, g h := by
    rw [← lintegral_const_mul' A g ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with h hh using hpoint h hh
  apply (mul_le_mul_right he (ENNReal.ofReal (√n))).trans
  rw [mul_left_comm]
  exact mul_le_mul_right (field_lintegral hR hμ hd hs (half_pos hγ) n b) A

end GraphClustering.Pressure.Original
end
