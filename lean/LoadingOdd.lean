module

public import LoadingConstants
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option warningAsError true

@[expose] public section

namespace GraphClustering

/-- Complete the square without assuming the variance term is positive. -/
private theorem quadratic_bound {y A d E t x : ℝ}
    (hd : 0 ≤ d) (hE : 0 ≤ E) (ht : 0 < t) (htx : t ≤ x) (hs : A^2 ≤ 2 * E * d) :
    y*A/x - y^2*d/(2*t*x) ≤ E := by
  have hx := ht.trans_le htx
  rcases hd.eq_or_lt with h | h
  · have hz : A = 0 := by nlinarith only [hs, show 2 * E * d = 0 by rw [← h, mul_zero]]
    simpa only [hz, ← h, mul_zero, zero_div, sub_zero] using hE
  field_simp
  apply le_of_mul_le_mul_left _ h
  linarith only [sq_nonneg (A*t - y*d), mul_le_mul_of_nonneg_right hs (sq_nonneg t),
    mul_le_mul_of_nonneg_left htx (show 0 ≤ 2 * E * d * t by positivity)]

/-- Covariance control for the positive third moment correction in (75). -/
private theorem odd_correction {r q m : ℝ}
    (hr : 0 ≤ r) (hq : 0 ≤ q) (hq2 : q ≤ 2) (hv : r^2 ≤ q)
    (hm : m ≤ 2*r) (hc : (m-r*q)^2 ≤ (q-r^2)*q*(2-q)) :
    2 * (max (21/100*m - r*q/2) 0)^2 ≤ oddBound q * (q-r^2) := by
  have hz := sub_nonneg.mpr hq2
  have hE : 0 ≤ oddBound q := by unfold oddBound; positivity
  by_cases hD : 21/100*m - r*q/2 ≤ 0
  · rw [max_eq_right hD]
    simpa using mul_nonneg hE (sub_nonneg.mpr hv)
  have hDpos := lt_of_not_ge hD
  have hC : 0 ≤ m - r*q := by linarith only [hDpos, mul_nonneg hr hq]
  have hzpos : 0 < 2-q := by
    rcases hz.eq_or_lt with h | h
    · have h2 : q = 2 := by linarith
      rw [h2] at hDpos
      linarith
    exact h
  rw [max_eq_left hDpos.le]
  let k := max (21/25-q) 0
  have hcomp : 2*(2-q)*(21/100*m-r*q/2) ≤ (m-r*q)*k := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_left _ _) hC)
    linarith only [mul_le_mul_of_nonneg_left hm hq]
  have hcomp2 := pow_le_pow_left₀ (mul_nonneg (by positivity) hDpos.le) hcomp 2
  change _ ≤ q * k^2 / (2 * (2-q)) * (q-r^2)
  rw [div_mul_eq_mul_div (q*k^2), le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hzpos
  linarith only [hcomp2, mul_le_mul_of_nonneg_right hc (sq_nonneg k)]

/-- Appendix R, Lean Lemma 24, Step 2. Bound the integrated odd terms, including the
endpoints and laws with zero variance. Here m is the third moment. -/
theorem loading_odd {r q m a b : ℝ} (hr : 0 ≤ r) (hr2 : r ≤ Real.sqrt 2)
    (hq : 0 ≤ q) (hq2 : q ≤ 2) (hrq : q ≤ Real.sqrt 2*r) (hv : r^2 ≤ q)
    (hm : m ≤ 2*r) (hc : (m-r*q)^2 ≤ (q-r^2)*q*(2-q)) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a*b*b^2*max (21/100*m-r*q/2) 0*Real.sqrt 2/(1+a*b*r*Real.sqrt 2))*q -
      ((a*b)^2*r^2/(2*(1+a*b*r^2)*(1+a*b*r*Real.sqrt 2)))*(q-r^2) ≤ b^4 * oddBound q := by
  let D := max (21/100*m - r*q/2) 0
  have hs2 := Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))
  have hqr : q^2 ≤ 2*r^2 := by
    have h := pow_le_pow_left₀ hq hrq 2
    rwa [mul_pow, hs2] at h
  have hcorr : 2 * D^2 ≤ oddBound q * (q-r^2) := odd_correction hr hq hq2 hv hm hc
  have hs : (b^2*D*Real.sqrt 2*q)^2 ≤ 2 * (b^4*oddBound q) * (r^2*(q-r^2)) := by
    simp only [mul_pow, hs2]
    linarith only [mul_le_mul_of_nonneg_left hqr (show 0 ≤ b^4*D^2*2 by positivity),
      mul_le_mul_of_nonneg_left hcorr (show 0 ≤ 2*b^4*r^2 by positivity)]
  have hE : 0 ≤ oddBound q := by
    have := sub_nonneg.mpr hq2
    unfold oddBound
    positivity
  have htx : 1+a*b*r^2 ≤ 1+a*b*r*Real.sqrt 2 := by
    linarith only [mul_le_mul_of_nonneg_left hr2 (show 0 ≤ a*b*r by positivity)]
  have h := quadratic_bound (y := a*b) (mul_nonneg (sq_nonneg r) (sub_nonneg.mpr hv))
    (mul_nonneg (pow_nonneg hb 4) hE) (by positivity) htx hs
  unfold D at h
  convert h using 1
  ring

end GraphClustering
