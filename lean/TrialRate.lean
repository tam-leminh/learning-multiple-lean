module

public import TrialScale
public import TrialBase
public import NetScales
public import NetGrid

/-! Uniform scale inequalities and a joint error budget over all candidates and signal levels. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Topology NNReal ENNReal Classical
namespace GraphClustering.TrialSearch

variable {ℓ n : ℕ} {Λ r l c₂ C c : ℝ}

/-- All scale requirements hold on the same tail of sample sizes.
K and R allow arbitrary fixed safety margins. -/
structure Rate (ℓ : ℕ) (C c c₂ K R r₀ : ℝ) (n : ℕ) : Prop where
  hn : 0 < n
  pos : 0 < dyadic c₂ n
  small : dyadic c₂ n ≤ r₀
  fourth : n * dyadic c₂ n ^ 4 ≤ 1
  lower : R ≤ n * dyadic c₂ n ^ 3
  mesh : 100*K ≤ n * dyadic c₂ n
  upper : dyadic c₂ n ≤ c₂ * rho n / 2
  scale : K * Path.scale n ≤ dyadic c₂ n
  noise : K * CandidateNet.noise n ≤ dyadic c₂ n
  sqrt : CandidateNet.noise n ≤ √(rho n)
  union : (↑(n+1) : ℝ≥0∞) * ↑(Fintype.card (CandidateNet.Index ℓ n)) *
    cost C c n (dyadic c₂ n) ≤ ENNReal.ofReal (1/(n:ℝ)^3)

theorem prefactor (ℓ : ℕ) (hC : 0 < C) (hn : 3 ≤ (n:ℝ)) (hCn : C ≤ n) :
    (↑(n+1) : ℝ) * (Fintype.card (CandidateNet.Index ℓ n):ℝ) *
      (C*((n:ℝ)+1)^3) ≤ (n:ℝ)^(4*ℓ+12) := by
  rw [CandidateNet.grid_size]
  push_cast
  have h₁ : (n:ℝ)+1 ≤ n^2 := by nlinarith
  have h₂ : 2*(n:ℝ)+1 ≤ n^2 := by nlinarith
  calc
    _ ≤ (n:ℝ)^2 * (((n:ℝ)^2)^ℓ * ((n:ℝ)^2)^ℓ * n * (n:ℝ)^2) *
        (n*((n:ℝ)^2)^3) := by gcongr; linarith
    _ = _ := by ring

theorem cost_bound (ℓ : ℕ) (hC : 0 < C) (hn : 3 ≤ (n:ℝ)) (hCn : C ≤ n)
    (he : ((4*ℓ+15:ℕ):ℝ) * log n ≤ c*(n*r^3)) :
    (↑(n+1) : ℝ≥0∞) * ↑(Fintype.card (CandidateNet.Index ℓ n)) * cost C c n r ≤
      ENNReal.ofReal (1/(n:ℝ)^3) := by
  have hp : 0 < (n:ℝ) := by linarith
  have hh : exp (-c*n*r^3) ≤ ((n:ℝ)^(4*ℓ+15))⁻¹ := by
    rw [show -c*n*r^3 = -(c*(n*r^3)) by ring,exp_neg]
    apply inv_anti₀ (by positivity)
    simpa only [Real.exp_natCast_mul,exp_log hp] using exp_le_exp.mpr he
  rw [cost,Probe.ex,← ENNReal.ofReal_natCast,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [← mul_assoc]
  refine (mul_le_mul (prefactor ℓ hC hn hCn) hh (by positivity) (by positivity)).trans_eq ?_
  field_simp
  ring

theorem fourth_bound (hc₂ : 0 < c₂) :
    ∀ᶠ n : ℕ in atTop, n * dyadic c₂ n ^ 4 ≤ 1 := by
  filter_upwards [dyadic_bounds hc₂,
    (Replicate.sqrt_test_zero (c₂/2)).eventually_le_const zero_lt_one] with n hu hh
  have h : dyadic c₂ n ≤ Replicate.testScale (c₂/2) n := hu.2.trans_eq (by
    unfold Replicate.testScale rho
    ring)
  have h₁ := pow_le_pow_left₀ (dyadic_pos c₂ n).le h 4
  have h₂ := pow_le_pow_left₀ (by positivity) hh 2
  rw [mul_pow,sq_sqrt (Nat.cast_nonneg _),← pow_mul,one_pow] at h₂
  exact (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg n)).trans h₂

theorem scale_bound (hc₂ : 0 < c₂) (K : ℝ) :
    ∀ᶠ n : ℕ in atTop, K * Path.scale n ≤ dyadic c₂ n := by
  filter_upwards [eventually_gt_atTop 0,(dyadic_growth hc₂).eventually (eventually_ge_atTop (K^3))]
    with n hn hg
  apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (dyadic_pos c₂ n).le
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (n:ℝ))
  rw [mul_pow,mul_left_comm,Replicate.scale_cube hn,mul_one]
  exact hg

theorem mesh_bound (hc₂ : 0 < c₂) (K : ℝ) :
    ∀ᶠ n : ℕ in atTop, K ≤ n * dyadic c₂ n := by
  filter_upwards [(dyadic_growth hc₂).eventually (eventually_ge_atTop K)] with n hg
  exact hg.trans (mul_le_mul_of_nonneg_left (pow_le_of_le_one (dyadic_pos c₂ n).le
    (dyadic_le_one c₂ n) (by decide : 3 ≠ 0)) (Nat.cast_nonneg n))

theorem noise_bounds (hc₂ : 0 < c₂) (K : ℝ) :
    ∀ᶠ n : ℕ in atTop, K * CandidateNet.noise n ≤ dyadic c₂ n ∧
      CandidateNet.noise n ≤ √(rho n) := by
  have h := Replicate.rho_zero.const_mul (K^2)
  rw [mul_zero] at h
  have hp : 0 < (c₂/8)^2 := by positivity
  filter_upwards [eventually_gt_atTop 0,Replicate.log_inf.eventually (eventually_ge_atTop 1),
    Replicate.rho_zero.eventually_le_const zero_lt_one,
    h.eventually_le_const hp,dyadic_bounds hc₂] with n hn hl hr hk hd
  have h₀ := zero_le_one.trans hl
  have hρ : 0 ≤ rho n := (Replicate.scale_pos hn).le.trans (Replicate.scale_le_rho hl)
  have he : CandidateNet.noise n ^ 2 = rho n ^ 3 := by
    rw [CandidateNet.noise,sq_sqrt (by positivity),rho,Replicate.rho_eq hn,
      Replicate.cube_root (by positivity)]
  have h₁ : c₂/8 * rho n ≤ dyadic c₂ n := by
    apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (dyadic_pos c₂ n).le
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (n:ℝ))
    rw [mul_pow,mul_left_comm,Replicate.rho_cube hn]
    linarith only [hd.1,mul_nonneg (pow_nonneg hc₂.le 3) h₀]
  constructor
  · apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (dyadic_pos c₂ n).le
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) h₁ 2)
    rw [mul_pow,he,mul_pow (c₂/8),show K^2 * rho n^3 = (K^2 * rho n)*rho n^2 by ring]
    exact mul_le_mul_of_nonneg_right hk (sq_nonneg _)
  · apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (sqrt_nonneg _)
    rw [he,sq_sqrt hρ]
    exact pow_le_of_le_one hρ hr (by decide : 3 ≠ 0)

/-- The model and one-run error constants fix the scale multiplier.
All deterministic margins can then be imposed by increasing n. -/
theorem rates (ℓ : ℕ) (hC : 0 < C) (hc : 0 < c) :
    ∀ᶠ c₂ : ℝ in atTop, 1 ≤ c₂ ∧ ∀ (K R : ℝ) {r₀ : ℝ}, 0 < r₀ →
      ∀ᶠ n : ℕ in atTop, Rate ℓ C c c₂ K R r₀ n := by
  have ht : Tendsto (fun x : ℝ => c * ((x/2)^3 / 16)) atTop atTop :=
    Tendsto.const_mul_atTop hc ((tendsto_pow_atTop (by decide : 3 ≠ 0) |>.comp
      (tendsto_id.atTop_div_const (by norm_num : (0:ℝ) < 2))).atTop_div_const
        (by norm_num : (0:ℝ) < 16))
  filter_upwards [eventually_ge_atTop 1,ht.eventually (eventually_ge_atTop
    ((4*ℓ+15:ℕ):ℝ))] with c₂ h₁ he
  refine ⟨h₁,?_⟩
  intro K R r₀ hr₀
  have hc₂ := zero_lt_one.trans_le h₁
  filter_upwards [eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (3:ℝ)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop C),
    (dyadic_zero hc₂).eventually_le_const hr₀, fourth_bound hc₂,
    (dyadic_growth hc₂).eventually (eventually_ge_atTop R),mesh_bound hc₂ (100*K),
    dyadic_bounds hc₂,scale_bound hc₂ K,noise_bounds hc₂ K] with
      n hn hn' hCn hs hf hg hm hd hsc hno
  refine ⟨hn,dyadic_pos c₂ n,hs,hf,hg,hm,hd.2,hsc,hno.1,hno.2,
    cost_bound ℓ hC hn' hCn ?_⟩
  refine (mul_le_mul_of_nonneg_right he (log_nonneg (by linarith : (1:ℝ) ≤ n))).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hd.1 hc.le)
  ring

end GraphClustering.TrialSearch
end
