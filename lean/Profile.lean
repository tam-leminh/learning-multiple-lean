module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
Appendix O, equation (48). At a common degree law we first integrate
the contributions at the two endpoints of a path. For length n + 1
the remaining contribution is D c^n (t t')^(n+1) J², where c is c_g.
The final bound allows either sign of the two graph interactions.
-/

open MeasureTheory Filter

namespace GraphClustering

/-- Nonnegativity of H and the bound on the edge-end moment J.
The measure μ is the common degree law. The functions q, q', r, r'
are evaluated at the sampled degree, so D J is the unnormalized
degree-weighted integral. -/
theorem profileMoment_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {K q q' r r' : Ω → ℝ} {D c H J : ℝ}
    (hc : 0 ≤ c) (hr : ∀ᵐ ω ∂μ, r ω ^ 2 ≤ q ω) (hr' : ∀ᵐ ω ∂μ, r' ω ^ 2 ≤ q' ω)
    (hK : Integrable (fun ω => K ω ^ 2) μ)
    (hq : Integrable (fun ω => q ω * q' ω) μ)
    (hrr : Integrable (fun ω => K ω * (r ω * r' ω)) μ)
    (hK₂ : (∫ ω, K ω ^ 2 ∂μ) = D * (1 + c))
    (hH : (∫ ω, q ω * q' ω ∂μ) = H)
    (hJ : (∫ ω, K ω * (r ω * r' ω) ∂μ) = D * J) :
    0 ≤ H ∧ D * J ^ 2 ≤ (1 + c) * H := by
  have hprod : ∀ᵐ ω ∂μ, (r ω * r' ω) ^ 2 ≤ q ω * q' ω := by
    filter_upwards [hr, hr'] with ω h h'
    rw [mul_pow]
    exact mul_le_mul h h' (sq_nonneg _) ((sq_nonneg _).trans h)
  constructor
  · rw [← hH]
    exact integral_nonneg_of_ae (hprod.mono fun ω h => (sq_nonneg _).trans h)
  -- Integrate the square of J K − (1+c) r r' to obtain Cauchy–Schwarz.
  have hcs :
      (∫ ω, (2 * J * (1 + c)) * (K ω * (r ω * r' ω)) ∂μ) ≤
      ∫ ω, J ^ 2 * K ω ^ 2 + (1 + c) ^ 2 * (q ω * q' ω) ∂μ := by
    apply integral_mono_ae (hrr.const_mul _) ((hK.const_mul _).add (hq.const_mul _))
    filter_upwards [hprod] with ω h
    change 2 * J * (1 + c) * (K ω * (r ω * r' ω)) ≤
      J ^ 2 * K ω ^ 2 + (1 + c) ^ 2 * (q ω * q' ω)
    linarith only [sq_nonneg (J * K ω - (1 + c) * (r ω * r' ω)),
      mul_le_mul_of_nonneg_left h (sq_nonneg (1 + c))]
  rw [integral_add (hK.const_mul _) (hq.const_mul _), integral_const_mul,
    integral_const_mul, integral_const_mul, hK₂, hH, hJ] at hcs
  apply le_of_mul_le_mul_left _ (show 0 < 1 + c by positivity)
  linarith only [hcs]

/-- The sum over positive path lengths converges under the two individual
subcritical graph assumptions. The summation index is the path length minus one. -/
theorem profilePaths_hasSum {c t t' : ℝ} (hc : 0 ≤ c)
    (ht : c * t ^ 2 < 1) (ht' : c * t' ^ 2 < 1) (D J : ℝ) :
    HasSum (fun n : ℕ => D * c ^ n * (t * t') ^ (n + 1) * J ^ 2)
      (D * (t * t') * J ^ 2 / (1 - c * (t * t'))) := by
  have hratio : |c * (t * t')| < 1 := by
    rw [abs_lt]
    constructor
    · linarith only [ht, ht', mul_nonneg hc (sq_nonneg (t + t'))]
    · linarith only [ht, ht', mul_nonneg hc (sq_nonneg (t - t'))]
  rw [div_eq_mul_inv]
  refine ((hasSum_geometric_of_abs_lt_one hratio).mul_left (D * (t * t') * J ^ 2)).congr_fun ?_
  intro n
  rw [mul_pow, pow_succ]
  ring

/-- The lower bound in (48), including the case of opposite signs. -/
theorem profileOverlap_bound {D c H J x : ℝ} (hD : 0 ≤ D) (hc : 0 ≤ c)
    (hH : 0 ≤ H) (hJ : D * J ^ 2 ≤ (1 + c) * H) (hx : c * x < 1) :
    H * (1 - |x|) / (1 + c * |x|) ≤ H + D * x * J ^ 2 / (1 - c * x) := by
  rcases le_total 0 x with hx' | hx'
  · rw [abs_of_nonneg hx']
    apply le_trans (b := H)
    · rw [div_le_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left
        (by linarith only [hx', mul_nonneg hc hx']) hH
    · exact le_add_of_nonneg_right (div_nonneg (by positivity) (sub_pos.mpr hx).le)
  · rw [abs_of_nonpos hx', mul_neg, ← sub_eq_add_neg,
      add_div' _ _ _ (sub_pos.mpr hx).ne', div_le_div_iff_of_pos_right (sub_pos.mpr hx)]
    linarith only [mul_le_mul_of_nonpos_left hJ hx']

/-- Equation (48) after grouping profile coordinates by path length.
The two subcriticality conditions suffice for the inequality. A positive
lower bound additionally needs H > 0 and |t t'| < 1. -/
theorem profile_overlap {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {K q q' r r' : Ω → ℝ} {D c H J t t' : ℝ}
    (hD : 0 ≤ D) (hc : 0 ≤ c) (ht : c * t ^ 2 < 1) (ht' : c * t' ^ 2 < 1)
    (hr : ∀ᵐ ω ∂μ, r ω ^ 2 ≤ q ω) (hr' : ∀ᵐ ω ∂μ, r' ω ^ 2 ≤ q' ω)
    (hK : Integrable (fun ω => K ω ^ 2) μ)
    (hq : Integrable (fun ω => q ω * q' ω) μ)
    (hrr : Integrable (fun ω => K ω * (r ω * r' ω)) μ)
    (hK₂ : (∫ ω, K ω ^ 2 ∂μ) = D * (1 + c))
    (hH : (∫ ω, q ω * q' ω ∂μ) = H)
    (hJ : (∫ ω, K ω * (r ω * r' ω) ∂μ) = D * J) :
    (H + ∑' n : ℕ, D * c ^ n * (t * t') ^ (n + 1) * J ^ 2 =
      H + D * (t * t') * J ^ 2 / (1 - c * (t * t'))) ∧
    H * (1 - |t * t'|) / (1 + c * |t * t'|) ≤
      H + D * (t * t') * J ^ 2 / (1 - c * (t * t')) := by
  obtain ⟨hH₀, hJ₀⟩ := profileMoment_bound hc hr hr' hK hq hrr hK₂ hH hJ
  constructor
  · rw [(profilePaths_hasSum hc ht ht' D J).tsum_eq]
  · apply profileOverlap_bound hD hc hH₀ hJ₀
    linarith only [ht, ht', mul_nonneg hc (sq_nonneg (t - t'))]

end GraphClustering
