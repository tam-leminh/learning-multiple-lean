module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! Pointwise bounds for the conditional moments in Appendix R, Lean Lemma 24. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section

open scoped Nat
open Finset

namespace GraphClustering

private theorem tail_ratio {f : ℕ → ℝ} {s c : ℝ} (hs : HasSum f s)
    (k : ℕ) (h : ∀ n, c * f (n + (k + 1)) ≤ f (n + k)) :
    c * (s - ∑ i ∈ range (k + 1), f i) ≤ s - ∑ i ∈ range k, f i := by
  have tail (j : ℕ) : s - ∑ i ∈ range j, f i = ∑' n, f (n + j) := by
    rw [sub_eq_iff_eq_add', hs.summable.sum_add_tsum_nat_add, hs.tsum_eq]
  rw [tail, tail, ← tsum_mul_left]
  exact (((summable_nat_add_iff (k + 1)).mpr hs.summable).mul_left c).tsum_le_tsum h
    ((summable_nat_add_iff k).mpr hs.summable)

private theorem factorial_ratio {t c : ℝ} (ht : 0 ≤ t) (m : ℕ)
    (h : c * t ^ 2 ≤ (m + 2 : ℝ) * (m + 1 : ℝ)) :
    c * (t ^ (m + 2) / ↑(m + 2)!) ≤ t ^ m / ↑(m)! := by
  have hpos : 0 < ((m)! : ℝ) := by exact_mod_cast Nat.factorial_pos m
  rw [Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) hpos, pow_add]
  convert mul_le_mul_of_nonneg_right h (show 0 ≤ t ^ m * ↑(m)! by positivity) using 1 <;> ring

/-- From degree four on, the successive ratios of the even series are
at most a sixth. -/
theorem loading_cosh {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 2) :
    Real.cosh t ≤ 1 + t ^ 2 / 2 + t ^ 4 / 20 := by
  have h := tail_ratio (c := 6) (Real.hasSum_cosh t) 2 (by
    intro n
    rw [show 2 * (n + (2 + 1)) = 2 * (n + 2) + 2 by ring]
    apply factorial_ratio ht
    push_cast
    nlinarith [sq_nonneg (n : ℝ), Nat.cast_nonneg (α := ℝ) n])
  norm_num [sum_range_succ, Nat.factorial] at h
  linarith

/-- Starting at degree three the odd series has successive ratios at
most a fifth, giving a cubic coefficient of 5/24. -/
theorem loading_sinh {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 2) :
    Real.sinh t ≤ t + 21 / 100 * t ^ 3 := by
  have h := tail_ratio (c := 5) (Real.hasSum_sinh t) 1 (by
    intro n
    rw [show 2 * (n + (1 + 1)) + 1 = 2 * (n + 1) + 1 + 2 by ring]
    apply factorial_ratio ht
    push_cast
    nlinarith [sq_nonneg (n : ℝ), Nat.cast_nonneg (α := ℝ) n])
  norm_num [sum_range_succ, Nat.factorial] at h
  linarith [pow_nonneg ht 3]

theorem loading_cosh_lower {t : ℝ} (ht : 0 ≤ t) :
    1 + t ^ 2 / 2 ≤ Real.cosh t := by
  have h := (Real.hasSum_cosh t).summable.sum_le_tsum (range 2)
    (fun i _ => div_nonneg (pow_nonneg ht _) (Nat.cast_nonneg _))
  rw [(Real.hasSum_cosh t).tsum_eq] at h
  norm_num [sum_range_succ, Nat.factorial] at h
  exact h

theorem loading_exp_lower {t : ℝ} (ht : 0 ≤ t) :
    1 + t + t ^ 2 / 2 ≤ Real.exp t :=
  Real.quadratic_le_exp_of_nonneg ht

end GraphClustering
