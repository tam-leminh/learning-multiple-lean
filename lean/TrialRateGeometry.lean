module

public import TrialRate
public import GraphBitPosterior

/-! Signal separation and deterministic error bounds for the attenuated search. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Topology NNReal ENNReal Classical
namespace GraphClustering.TrialSearch

variable {ℓ n : ℕ} {Λ r l c₂ C c : ℝ}
variable {s u x K U V σ : ℝ}

theorem level_sqrt_upper (hr : 0 < r) (hu' : u ≤ 1+1.01*r) :
    √u ≤ 1+0.505*r := sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩

theorem small_coefficient (hr : 0 < r) (hr' : r ≤ 1/100)
    (hu : u ≤ 1-3*r) (h : |s - √u*(1-x^2/2)| ≤ r/40) : far r s := by
  have hs : √u ≤ 1-1.5*r := sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩
  unfold far
  linarith only [(abs_le.mp h).2,hs,mul_nonneg (sqrt_nonneg u) (sq_nonneg x),hr]

theorem far_of_gap (hr : 0 < r) (hr' : r ≤ 1/100) (hu : 0 ≤ u) (hu' : u ≤ 1+1.01*r)
    (h : |s - √u*(1-x^2/2)| ≤ r/40) (hx : 2*√r ≤ x) : far r s := by
  have hx' := pow_le_pow_left₀ (by positivity) hx 2
  rw [mul_pow,sq_sqrt hr.le] at hx'
  have h₁ := mul_le_mul_of_nonneg_left hx' (Real.sqrt_zero.symm.le.trans (sqrt_le_sqrt hu))
  have h₂ := mul_le_mul_of_nonneg_right (level_sqrt_upper hr hu')
    (show 0 ≤ 1-2*r by linarith)
  unfold far
  linarith only [(abs_le.mp h).2,h₁,h₂,hr,sq_nonneg r]

theorem near_of_gap (hr : 0 < r) (hr' : r ≤ 1/100) (hu : 1+r ≤ u) (hu' : u ≤ 1+1.01*r)
    (h : |s - √u*(1-x^2/2)| ≤ r/40) (hx0 : 0 ≤ x) (hx : x ≤ r) : near r s := by
  obtain ⟨hl,hh⟩ := abs_le.mp h
  have hs : 1+0.45*r ≤ √u := Real.le_sqrt_of_sq_le (by nlinarith)
  have ht := level_sqrt_upper hr hu'
  have hm := mul_le_mul_of_nonneg_right (show √u ≤ 2 by linarith) (sq_nonneg x)
  unfold near
  constructor
  · nlinarith only [hl,hs,hm,pow_le_pow_left₀ hx0 hx 2,
      mul_le_mul_of_nonneg_left hr' hr.le,hr]
  linarith only [hh,ht,mul_nonneg (sqrt_nonneg u) (sq_nonneg x),hr]

theorem covariance_rate (hK : 1 ≤ K) (hU : 1 ≤ U) (hV : 1 ≤ V) (hc₂ : 1 ≤ c₂)
    (hno : CandidateNet.noise n ≤ √(rho n)) :
    U*V*(K*CandidateNet.noise n + 2*√(c₂*rho n)) ≤ U*V*(K+2*√c₂)*√(rho n) := by
  rw [sqrt_mul (zero_le_one.trans hc₂),mul_assoc (U*V),add_mul,mul_assoc (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hno (zero_le_one.trans hK)) le_rfl)
    (mul_nonneg (zero_le_one.trans hU) (zero_le_one.trans hV))

theorem risk_rate (hK : 1 ≤ K) (hn : 0 < n) :
    ENNReal.ofReal (K/(n:ℝ)^3) + ENNReal.ofReal (1/(n:ℝ)^3) +
      GraphSample.BitPosterior.cost 1 n ℓ ≤ ENNReal.ofReal ((K+1+ℓ)/(n:ℝ)^2) := by
  have hK' := zero_lt_one.trans_le hK
  have hcp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hb : (n:ℝ)^3 ≤ GraphSample.BitPosterior.N n := by
    exact_mod_cast (Nat.le_succ _).trans (GraphSample.BitPosterior.N_bounds n).1
  have hn' : (n:ℝ)^2 ≤ (n:ℝ)^3 :=
    pow_le_pow_right₀ (by exact_mod_cast hn : 1 ≤ (n:ℝ)) (by decide)
  rw [GraphSample.BitPosterior.cost, Nat.cast_one,one_mul,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [add_div,← add_div]
  apply add_le_add
  · exact div_le_div_of_nonneg_left (by positivity) (by positivity) hn'
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hb).trans_eq ?_
  field_simp

/-- Excess estimate on a return. Nonnegativity of the reported excess
allows truncation of the target even when l is subcritical. -/
theorem excess_return {σ₀ : ℝ} (h0 : 0 < σ₀) (hσ : σ₀ ≤ σ) (hσ' : σ ≤ 1)
    (hr : 0 ≤ r) (hl : 1-3*r < σ*l) (hu : σ*l ≤ 1+1.01*r) :
    |(1/σ-1) - max (l-1) 0| ≤ 3*r/σ₀ := by
  have hp := h0.trans_le hσ
  have h₁ : 1 ≤ 1/σ := (le_div_iff₀ hp).mpr (by simpa)
  refine le_trans ?_ (div_le_div_of_nonneg_left (by positivity) h0 hσ)
  have he : |(1/σ-1) - (l-1)| ≤ 3*r/σ := by
    rw [show (1/σ-1) - (l-1) = (1-σ*l)/σ by field_simp; ring,
      abs_div,abs_of_pos hp,div_le_div_iff_of_pos_right hp,abs_le]
    constructor <;> linarith
  rcases le_total 0 (l-1) with h|h
  · rwa [max_eq_left h]
  rw [max_eq_right h,sub_zero,abs_of_nonneg (sub_nonneg.mpr h₁)]
  linarith [(abs_le.mp he).2]

theorem excess_abstain (hr : 0 ≤ r) (hl : l < 1+1.01*r) :
    |0 - max (l-1) 0| ≤ 1.01*r := by
  rw [zero_sub,abs_neg,abs_of_nonneg (le_max_right _ _)]
  exact max_le (by linarith) (by positivity)

theorem above_lower (hl : 1-3*r < σ*l) (hs : σ ≤ 1) (hp : 0 ≤ l) : 1-3*r < l :=
  hl.trans_le (mul_le_of_le_one_left hp hs)

theorem rho_scaled (hc₂ : 0 ≤ c₂) (hn : 0 < n) :
    c₂ * rho n = (c₂^3 * log n / n)^(1/3:ℝ) := by
  rw [rho,Replicate.rho_eq hn,mul_div_assoc,mul_rpow (by positivity)
    (div_nonneg (log_natCast_nonneg _) (by positivity)),← Real.rpow_natCast_mul hc₂]
  norm_num

theorem risk_scale :
    ∀ᶠ n : ℕ in atTop, 0 < rho n ∧ 1/(n:ℝ)^2 ≤ rho n := by
  filter_upwards [eventually_gt_atTop 0,Replicate.log_inf.eventually (eventually_ge_atTop 1)]
    with n hn hl
  have hp := Replicate.scale_pos hn
  have hu := Replicate.scale_upper hn
  refine ⟨hp.trans_le (Replicate.scale_le_rho hl),?_⟩
  refine le_trans ?_ (Replicate.scale_le_rho hl)
  have h₁ : 1/(n:ℝ) = Path.scale n ^ 3 := by
    rw [div_eq_iff (by positivity),mul_comm,Replicate.scale_cube hn]
  refine le_trans ?_ (h₁.le.trans (pow_le_of_le_one hp.le hu (by decide : 3 ≠ 0)))
  exact div_le_div_of_nonneg_left zero_le_one (by positivity)
    (by nlinarith [show 1 ≤ (n:ℝ) by exact_mod_cast hn])

/-- Convert a uniform error bound on any good event to the squared loss
of the clipped rule. The exceptional set need not be measurable. -/
theorem clipped_mse {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {E : Set Ω} {y : Ω → ℝ} {θ δ : ℝ}
    (hr : 0 ≤ r) (hδ : 0 ≤ δ) (hθ : |θ| ≤ 1) (hy : ∀ w, |y w| ≤ 1)
    (hE : μ E ≤ ENNReal.ofReal δ) (hg : ∀ w ∉ E, |y w - θ| ≤ C*√r) :
    (∫⁻ w, ENNReal.ofReal ((y w - θ)^2) ∂μ) ≤ ENNReal.ofReal (C^2*r + 4*δ) := by
  let D := E.indicator (fun _ => ENNReal.ofReal 4)
  have hh (w) : ENNReal.ofReal ((y w - θ)^2) ≤ ENNReal.ofReal (C^2*r) + D w := by
    rw [← sq_abs]
    by_cases hw : w ∈ E
    · rw [show D w = ENNReal.ofReal 4 from Set.indicator_of_mem hw _]
      refine le_add_left (ENNReal.ofReal_le_ofReal ?_)
      have hb := (abs_sub _ _).trans (add_le_add (hy w) hθ)
      nlinarith [abs_nonneg (y w - θ)]
    refine le_add_right (ENNReal.ofReal_le_ofReal ?_)
    simpa only [mul_pow,sq_sqrt hr] using pow_le_pow_left₀ (abs_nonneg _) (hg w hw) 2
  refine (lintegral_mono hh).trans ?_
  rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one,
    ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4)]
  apply add_le_add le_rfl
  refine (lintegral_indicator_le _ _).trans ?_
  rw [setLIntegral_const]
  exact mul_le_mul_of_nonneg_left hE bot_le

end GraphClustering.TrialSearch
end
