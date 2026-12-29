module

public import LoadingConstants
public import LoadingSeries
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option autoImplicit false
set_option warningAsError true

@[expose] public section

namespace GraphClustering

/-- Coefficient of β⁴ V⁴ in the pointwise version of (74). -/
noncomputable def evenCoeff (q : ℝ) : ℝ :=
  if q < 1 then q * max (4 / 5 - q) 0 / 8
  else -(q * (q - 4 / 5)) / (8 * (1 + q + q ^ 2 / 2))

private theorem even_coeff_le {q d : ℝ} (hq : 0 ≤ q)
    (hd : 1 ≤ d) (hdq : d ≤ 1 + q + q ^ 2 / 2) :
    q * (4 / 5 - q) / 8 ≤ evenCoeff q * d := by
  unfold evenCoeff
  by_cases h : q < 1
  · rw [ite_eq_left h]
    have hmax := le_max_right (4 / 5 - q) (0 : ℝ)
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hd)
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hq) (by norm_num)
  · rw [ite_eq_right h, div_mul_eq_mul_div,
        le_div_iff₀ (by positivity : 0 < 8 * (1 + q + q ^ 2 / 2))]
    have hp : 0 ≤ q * (q - 4 / 5) := mul_nonneg hq (by linarith)
    linarith only [mul_le_mul_of_nonneg_left hdq hp]

/-- Step 1 of Lemma 24. For u = β² V² q / 2, compare A / exp u with
A / (1 + u + u² / 2) before bounding the signed remainder. -/
theorem loading_even_point {A q b x : ℝ} (hq : 0 ≤ q) (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (hx : 0 ≤ x) (hx2 : x ^ 2 ≤ 2) (hA : 0 < A)
    (hup : A ≤ 1 + b ^ 2 * x ^ 2 * q / 2 + b ^ 4 * x ^ 4 * (2 * q) / 20) :
    Real.log A ≤ (b ^ 2 * q / 2) * x ^ 2 + (b ^ 4 * evenCoeff q) * x ^ 4 := by
  let u := b ^ 2 * x ^ 2 * q / 2
  let d := 1 + u + u ^ 2 / 2
  have hu : 0 ≤ u := by unfold u; positivity
  have huq : u ≤ q := by
    have hbx : b ^ 2 * x ^ 2 ≤ 2 :=
      (mul_le_of_le_one_left (pow_nonneg hx 2) (pow_le_one₀ hb hb1)).trans hx2
    unfold u
    linarith only [mul_le_mul_of_nonneg_right hbx hq]
  have hd : 1 ≤ d := by unfold d; linarith only [hu, sq_nonneg u]
  have hdq : d ≤ 1 + q + q ^ 2 / 2 := by
    unfold d
    linarith only [huq, pow_le_pow_left₀ hu huq 2]
  have hdpos : 0 < d := lt_of_lt_of_le zero_lt_one hd
  have hlog := Real.log_le_sub_one_of_pos (div_pos hA (Real.exp_pos u))
  rw [Real.log_div hA.ne' (Real.exp_pos u).ne', Real.log_exp] at hlog
  have hcomp : A / Real.exp u ≤ A / d :=
    div_le_div_of_nonneg_left hA.le hdpos (loading_exp_lower hu)
  have hres : A / d - 1 ≤ (b ^ 4 * evenCoeff q) * x ^ 4 := by
    rw [sub_le_iff_le_add, div_le_iff₀ hdpos]
    have hc := mul_le_mul_of_nonneg_left (even_coeff_le hq hd hdq)
      (show 0 ≤ b ^ 4 * x ^ 4 by positivity)
    unfold d u at hc ⊢
    linarith only [hup, hc]
  unfold u at hlog hcomp
  linarith only [hlog, hcomp, hres]

/-- Average the signed remainder using the appropriate endpoint of
q² ≤ E[V⁴] ≤ 2q. -/
theorem loading_even {q m : ℝ} (hq : 0 ≤ q) (hm : q ^ 2 ≤ m) (hm2 : m ≤ 2 * q) :
    evenCoeff q * m ≤ evenBound q := by
  unfold evenCoeff evenBound
  by_cases h : q < 1
  · rw [ite_eq_left h, ite_eq_left h]
    have hmax := le_max_right (4 / 5 - q) (0 : ℝ)
    linarith only [mul_le_mul_of_nonneg_left hm2 (mul_nonneg hq hmax)]
  · rw [ite_eq_right h, ite_eq_right h, div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith only [mul_le_mul_of_nonneg_left hm
      (mul_nonneg hq (show 0 ≤ q - 4 / 5 by linarith))]

end GraphClustering
