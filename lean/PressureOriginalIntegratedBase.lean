module

public import PressureOriginalF
public import PressureClip

/-! Rewrite the exponent in field coordinates, keeping separate the
fluctuations of the total degree and of the logarithmic loading integral. -/

@[expose] public section
noncomputable section
open Finset Real MeasureTheory GraphClustering.Degree GraphClustering.PairCount
open scoped Classical
namespace GraphClustering.Pressure.Original

variable {n ℓ : ℕ} {η : Param ℓ} {e' : Triple ℓ} {μ ν : ℕ → Measure ℝ}
variable {d : Fin n → ℕ} {v : Fin n → ℝ} {h b ρ δ K : ℝ}

private theorem abs_tanh (h : ℝ) : |tanh h| = tanh |h| := by
  rcases le_total 0 h with hh|hh
  · rw [abs_of_nonneg (tanh_nonneg hh),abs_of_nonneg hh]
  · rw [abs_of_nonpos hh,← abs_neg (tanh h),← Real.tanh_neg,
      abs_of_nonneg (tanh_nonneg (neg_nonneg.mpr hh))]

private theorem log_penalty (hr : 0 < ρ) (h : ℝ) :
    log (1+(1+ρ⁻¹)*sinh h^2) = 2*log (cosh h) + log (penalty ρ (tanh h)) := by
  have hp : 0 < penalty ρ (tanh h) := by unfold penalty; positivity
  rw [← PairCount.Original.penalty_tanh hr,
    Real.log_mul (pow_ne_zero 2 (cosh_pos _).ne') hp.ne',Real.log_pow,Nat.cast_ofNat]

/-- The degree correction has a global quadratic envelope, uniform even
as the field varies. -/
theorem log_penalty_bounds (hδ : 0 < δ) (hr : δ ≤ ρ) (h : ℝ) :
    0 ≤ log (1+(1+ρ⁻¹)*sinh h^2) ∧
    log (1+(1+ρ⁻¹)*sinh h^2) ≤ (1+δ⁻¹)*h^2 := by
  have hρ := hδ.trans_le hr
  refine ⟨Real.log_nonneg (le_add_of_nonneg_right (by positivity)),?_⟩
  have hc : cosh h ≤ exp (h^2/2) := by
    have hu := series_even (a := 1) (abs_nonneg h) (show (0:ℝ) ≤ h^2/2 by positivity)
      (by rw [sq_abs]; linarith [sq_nonneg h]) (by rw [sq_abs,one_mul])
    rwa [Real.cosh_abs,one_mul,add_sub_cancel] at hu
  have hl := Real.log_le_log (cosh_pos h) hc
  rw [Real.log_exp] at hl
  have ht := pow_le_pow_left₀ (abs_nonneg _) (PairCount.Original.abs_tanh_le h) 2
  rw [sq_abs,sq_abs] at ht
  have hp : 0 < penalty ρ (tanh h) := by unfold penalty; positivity
  have hu := Real.log_le_sub_one_of_pos hp
  rw [penalty,add_sub_cancel_left] at hu
  have hv := (hu.trans (div_le_div_of_nonneg_right ht hρ.le)).trans
    (div_le_div_of_nonneg_left (sq_nonneg h) hδ hr)
  rw [log_penalty hρ,add_mul,one_mul,inv_mul_eq_div]
  exact add_le_add (by linarith only [hl]) hv

private theorem exponent_field (hν : Laws η e' ν) (hρ : 0 < ρ)
    (k : ℕ) (z : ℝ) :
    exponent ν ρ |tanh h| |b| k z =
      logCosh (ν k) k |h| |b| z - k/2*log (1+(1+ρ⁻¹)*sinh |h|^2) := by
  let _ := hν.prob k
  rw [exponent,abs_tanh,logCosh_site (hν.bounds k),log_penalty hρ]
  ring

def fieldCost (δ K : ℝ) := (8 + (1 + δ⁻¹)/2) * K

theorem fieldCost_nonneg (hδ : 0 < δ) (hK : 0 ≤ K) : 0 ≤ fieldCost δ K := by
  unfold fieldCost
  positivity

private theorem error_total {X Y D L : ℝ} (hδ : 0 < δ) (hK : 0 ≤ K) (hn : 0 < n)
    (hL : 0 ≤ L) (hL' : L ≤ (1+δ⁻¹)*h^2)
    (hd : |(size d:ℝ)-n*D| ≤ K*√n)
    (he : |(n:ℝ)⁻¹ * X - Y| ≤ 8*(h^2+b^2)*(K/√n)) :
    X - size d/2*L ≤ n*(Y - D/2*L) + fieldCost δ K*√n*(h^2+b^2) := by
  have hm : (0:ℝ) < n := by positivity
  have hr : 0 < √(n:ℝ) := by positivity
  have hu := mul_le_mul_of_nonneg_left ((le_abs_self _).trans he) hm.le
  rw [mul_sub,← mul_assoc,mul_inv_cancel₀ hm.ne',one_mul,
    show (n:ℝ) * (8*(h^2+b^2)*(K/√n)) = 8*K*√n*(h^2+b^2) by
      field_simp
      rw [Real.sq_sqrt hm.le]
      ring] at hu
  have hl : (n*D - size d) * L ≤ K * √n * ((1+δ⁻¹)*(h^2+b^2)) := by
    rw [abs_sub_comm] at hd
    exact mul_le_mul ((le_abs_self _).trans hd)
      (hL'.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg b))
        (by positivity))) hL (by positivity)
  unfold fieldCost
  linarith only [hu,hl]

/-- Step 4 at arbitrary fixed marks, before any use of the population
envelope for F. -/
theorem integrated_le_F (hν : Laws η e' ν) (hv : ∀ i, v i ∈ Set.Icc (0:ℝ) (√2))
    (hδ : 0 < δ) (hρ : δ ≤ ρ) (hK : 0 ≤ K) (hn : 0 < n)
    (hd : |(size d:ℝ) - n * mean η| ≤ K * √n)
    (he : |(n:ℝ)⁻¹ * (∑ i, logCosh (ν (d i)) (d i) |h| |b| (v i)) -
      ∑' k, mass η k * ∫ z, logCosh (ν k) k |h| |b| z ∂μ k| ≤
        8*(|h|^2+|b|^2)*(K/√n)) :
    integrated ν d v ρ b (tanh h) ≤
      exp (n*F η μ ν ρ |h| |b| + fieldCost δ K*√n*(h^2+b^2)) := by
  refine (integrated_le hν d hv ρ b (Real.abs_tanh_lt_one h).le).trans (exp_le_exp.mpr ?_)
  simp_rw [exponent_field hν (hδ.trans_le hρ)]
  rw [sum_sub_distrib,← sum_mul,← sum_div,← size_cast,F]
  obtain ⟨hl,hu⟩ := log_penalty_bounds hδ hρ |h|
  rw [sq_abs] at hu
  rw [sq_abs,sq_abs] at he
  exact error_total hδ hK hn hl hu hd he

end GraphClustering.Pressure.Original
end
