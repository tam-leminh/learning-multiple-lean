module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option warningAsError true

@[expose] public section

namespace GraphClustering

/-- Appendix R, Lean Lemma 24, Step 2. Bound the log increment by a quadratic
on the segment from b to a. Parametrizing the segment in that direction
makes the derivative of the gap nonnegative for either order of a and b. -/
theorem loading_log_gap {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hac : a ≤ c) (hbc : b ≤ c) :
    Real.log (1 + a) - Real.log (1 + b) ≤
      (a - b) / (1 + b) - (a - b)^2 / (2 * (1 + b) * (1 + c)) := by
  have hc := hb.trans hbc
  let x (t : ℝ) := t * (a - b)
  let f (t : ℝ) := x t / (1 + b) - (x t)^2 / (2 * (1 + b) * (1 + c)) -
    Real.log (1 + b + x t)
  let g (t : ℝ) := t * (a - b)^2 * (c - b - x t) /
    ((1 + b) * (1 + c) * (1 + b + x t))
  have hpos (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 < 1 + b + x t := by
    dsimp [x]
    linarith only [mul_nonneg ht.1 ha, mul_nonneg (sub_nonneg.mpr ht.2) hb]
  have hd (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : HasDerivAt f (g t) t := by
    have hx : HasDerivAt x (a - b) t := hasDerivAt_mul_const _
    have hp := hpos t ht
    convert ((hx.div_const (1 + b)).sub
      ((hx.fun_pow 2).div_const (2 * (1 + b) * (1 + c)))).sub
      ((hx.const_add (1 + b)).log hp.ne') using 1
    dsimp [g]
    field_simp
    dsimp [x]
    ring
  obtain ⟨t, ht, hs⟩ := exists_hasDerivAt_eq_slope f g zero_lt_one
    (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
    (fun u hu => hd u (Set.Ioo_subset_Icc_self hu))
  have hcx : 0 ≤ c - b - x t := by
    dsimp [x]
    linarith only [mul_le_mul_of_nonneg_left hac ht.1.le,
      mul_le_mul_of_nonneg_left hbc (sub_nonneg.mpr ht.2.le)]
  have hg : 0 ≤ g t := div_nonneg (mul_nonneg (mul_nonneg ht.1.le (sq_nonneg _)) hcx)
    (mul_nonneg (by positivity) (hpos t (Set.Ioo_subset_Icc_self ht)).le)
  rw [hs] at hg
  simp only [f, x, one_mul, zero_mul, sub_zero, div_one, zero_div, add_zero,
    show 1 + b + (a - b) = 1 + a by ring, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hg
  linarith only [hg]

end GraphClustering
