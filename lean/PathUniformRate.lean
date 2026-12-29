module

public import PathUniform
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The polynomial loss of the change of law and all polylogarithmic
basis factors can be paid for by choosing b strictly above 3(M+k). -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section

open Filter Real
open scoped Topology

namespace GraphClustering.Path

private theorem polylog_absorb (C : ℝ) (q : ℕ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n : ℕ in atTop, C * (log n)^q ≤ (n:ℝ)^r := by
  have h := ((isLittleO_log_rpow_rpow_atTop (q:ℝ) hr).tendsto_div_nhds_zero.comp
    tendsto_natCast_atTop_atTop).const_mul C
  rw [mul_zero] at h
  filter_upwards [eventually_gt_atTop 0, h.eventually (ge_mem_nhds zero_lt_one)] with n hn he
  change C * ((log n)^(q:ℝ) / (n:ℝ)^r) ≤ 1 at he
  rwa [rpow_natCast, ← mul_div_assoc, div_le_one (by positivity)] at he

/-- Quantitative growth computation. The exponent b is independent
of the fixed moment constants, coefficient cap and logarithmic power. -/
theorem uniform_polylog_rate {A B K M k : ℝ} {b : ℕ} (hA : 0 ≤ A)
    (hB : 0 ≤ B) (hK : 0 ≤ K) (hb : 3 * (M+k) < (b:ℝ)) (d : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, (N:ℝ) ≤ K * (1+log n)^d →
      (n:ℝ)^k * (momentFactor b * (A * B * N)^(2*b) * (n:ℝ)^(-(b:ℝ)/3)) ≤
        (n:ℝ)^(-M) := by
  let r := (b:ℝ)/3 - (M+k)
  have hr : 0 < r := by unfold r; linarith
  let C := momentFactor b * (A * B * (K * 2^d))^(2*b)
  filter_upwards [polylog_absorb C (d*(2*b)) hr, eventually_gt_atTop 0,
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
      (eventually_ge_atTop 1)] with n hpoly hn hlog
  intro N hN
  have h1 : 1 ≤ log n := hlog
  have h0 := zero_le_one.trans h1
  have hn' : 0 < (n:ℝ) := by positivity
  have hcard : (N:ℝ) ≤ K * (2^d * (log n)^d) := by
    rw [← mul_pow]
    exact hN.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith only [h1]) _) hK)
  have hfac : 0 ≤ momentFactor b := by unfold momentFactor; positivity
  have hbound : momentFactor b * (A * B * N)^(2*b) ≤ (n:ℝ)^r := by
    apply le_trans _ hpoly
    unfold C
    rw [pow_mul (log n) d (2*b), mul_assoc (momentFactor b), ← mul_pow]
    apply mul_le_mul_of_nonneg_left _ hfac
    refine pow_le_pow_left₀ (by positivity) ?_ _
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hcard (mul_nonneg hA hB)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hbound
    (rpow_nonneg hn'.le (-(b:ℝ)/3))) (rpow_nonneg hn'.le k)).trans_eq ?_
  rw [← rpow_add hn', ← rpow_add hn']
  congr 1
  unfold r
  ring

end GraphClustering.Path
end
