module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

set_option autoImplicit false
set_option warningAsError true

@[expose] public section

namespace GraphClustering

/-- The coefficient of β⁴ in the even bound (74). -/
noncomputable def evenBound (q : ℝ) : ℝ :=
  if q < 1 then q ^ 2 * max (4 / 5 - q) 0 / 4
  else -(q ^ 3 * (q - 4 / 5)) / (8 * (1 + q + q ^ 2 / 2))

/-- The coefficient in (75). Division in ℝ gives the stated value zero at q = 2. -/
noncomputable def oddBound (q : ℝ) : ℝ :=
  q * (max (21 / 25 - q) 0) ^ 2 / (2 * (2 - q))

/-- Appendix R, Lean Lemma 24, Step 3. The signed correction survives addition. -/
theorem loading_constants {q : ℝ} (hq : 0 ≤ q) (_hq2 : q ≤ 2) :
    evenBound q + oddBound q ≤ -(3 / 32) * (q - 1) := by
  unfold evenBound oddBound
  by_cases h : q < 1
  · rw [ite_eq_left h]
    by_cases h' : q < 21 / 25
    · have he : max (4 / 5 - q) 0 ≤ 21 / 25 - q := max_le (by linarith) (by linarith)
      rw [max_eq_left (sub_nonneg.mpr h'.le)]
      refine (add_le_add_left (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left he (sq_nonneg q)) (by norm_num : (0 : ℝ) ≤ 4)) _).trans ?_
      rw [← le_sub_iff_add_le', div_le_iff₀ (by linarith : 0 < 2 * (2 - q))]
      -- Center the residual polynomial at 3/5. Bound the quadratic
      -- coefficient using the chord through its endpoint values.
      let t := q - 3 / 5
      have hc : 0 ≤ 1407 / 125 - 312 / 25 * t - 8 * t ^ 2 := by
        unfold t
        linarith only [h', mul_nonneg hq (sub_nonneg.mpr h'.le)]
      have hl : 0 ≤ 498 / 3125 - 27 / 125 * t := by unfold t; linarith
      have hg := add_nonneg hl (mul_nonneg (sq_nonneg t) hc)
      unfold t at hg
      linarith only [hg]
    · rw [max_eq_right (by linarith : 4 / 5 - q ≤ 0),
          max_eq_right (by linarith : 21 / 25 - q ≤ 0)]
      simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, zero_div, add_zero]
      linarith
  · rw [ite_eq_right h, max_eq_right (by linarith : 21 / 25 - q ≤ 0)]
    simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, zero_div, add_zero]
    rw [div_le_iff₀ (by positivity : 0 < 8 * (1 + q + q ^ 2 / 2))]
    have ht : 0 ≤ q - 1 := sub_nonneg.mpr (le_of_not_gt h)
    linarith only [sq_nonneg (q - 1 - 11 / 20), sq_nonneg (q - 1),
      pow_nonneg ht 3, pow_nonneg ht 4]

end GraphClustering
