module

public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
Appendix J, proof of Lean Lemma 9, Step 2. We bound the first sum in (18)
uniformly in the horizon J. The contribution from the innermost ball
and the probability of exclusion are separate estimates in the paper.
-/

@[expose] public section

open Filter Real
open scoped Topology

namespace GraphClustering

noncomputable section

def shellScale (j : ℕ) : ℝ := j * log 2

/-- The residual score bound κⱼ for m < 2d, including κ₀ = 0. -/
def shellBarrier (m d : ℕ) (L : ℝ) (j : ℕ) : ℝ :=
  if j = 0 then 0 else L + ((d : ℝ) - m / 2) / 4 * shellScale j

/-- The sum over 0 ≤ j < J in (18), before the constant prefactor. -/
def shellSum (m d : ℕ) (L ε : ℝ) (J : ℕ) : ℝ :=
  ∑ j ∈ Finset.range J,
    exp (((m : ℝ) / 2 - d) * shellScale j + shellBarrier m d L j) *
      min 1 (ε * exp (shellScale j))

private theorem min_le_quarter_power {x : ℝ} (hx : 0 ≤ x) :
    min 1 x ≤ x ^ (1 / 4 : ℝ) := by
  rcases le_total x 1 with h | h
  · exact (min_le_right _ _).trans (Real.self_le_rpow_of_le_one hx h (by norm_num))
  · exact (min_le_left _ _).trans (Real.one_le_rpow h (by norm_num))

private theorem shell_term_le {m d : ℕ} (hmd : m < 2 * d)
    {L ε : ℝ} (hL : 0 ≤ L) (hε : 0 ≤ ε) (j : ℕ) :
    exp (((m : ℝ) / 2 - d) * shellScale j + shellBarrier m d L j) *
      min 1 (ε * exp (shellScale j)) ≤
    ε ^ (1 / 4 : ℝ) * exp L * exp (-log 2 / 8) ^ j := by
  -- The integer gap implies ζ ≥ 1/8, leaving decay of at least exp (−sⱼ/8).
  have hgap : (m : ℝ) + 1 ≤ 2 * (d : ℝ) := by
    exact_mod_cast (show m + 1 ≤ 2 * d from hmd)
  have hscale : 0 ≤ shellScale j :=
    mul_nonneg (Nat.cast_nonneg j) (Real.log_nonneg (by norm_num))
  have hκ : shellBarrier m d L j ≤ L + ((d : ℝ) - m / 2) / 4 * shellScale j := by
    unfold shellBarrier
    split
    · subst j
      simpa [shellScale] using hL
    · exact le_rfl
  refine (mul_le_mul_of_nonneg_left (min_le_quarter_power
    (mul_nonneg hε (exp_pos (shellScale j)).le)) (exp_pos _).le).trans ?_
  rw [Real.mul_rpow hε (exp_pos _).le, ← Real.exp_mul, mul_left_comm, ← Real.exp_add,
    mul_assoc (ε ^ (1 / 4 : ℝ)), ← Real.exp_natCast_mul, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hε _)
  apply Real.exp_le_exp.mpr
  have hscaled := mul_le_mul_of_nonneg_right hgap hscale
  unfold shellScale at *
  linarith only [hscaled, hκ]

/-- For every horizon, the shell sum is bounded by a constant times ε^(1/4). -/
theorem shellSum_le {m d : ℕ} (hmd : m < 2 * d) {L ε : ℝ}
    (hL : 0 ≤ L) (hε : 0 ≤ ε) (J : ℕ) :
    shellSum m d L ε J ≤ ε ^ (1 / 4 : ℝ) * exp L / (1 - exp (-log 2 / 8)) := by
  have hr : exp (-log 2 / 8) < 1 :=
    Real.exp_lt_one_iff.mpr (by linarith [Real.log_pos (show (1 : ℝ) < 2 by norm_num)])
  calc
    shellSum m d L ε J ≤
        ∑ j ∈ Finset.range J, ε ^ (1 / 4 : ℝ) * exp L * exp (-log 2 / 8) ^ j :=
      Finset.sum_le_sum fun j _ => shell_term_le hmd hL hε j
    _ ≤ _ := by
      rw [← Finset.mul_sum, le_div_iff₀ (sub_pos.mpr hr), mul_assoc, geom_sum_mul_neg]
      exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))

/-- For m < 2d any sequence of nonnegative tolerances tending to zero suffices.
The horizons may vary arbitrarily with the sample size. -/
theorem shellSum_tendsto_zero {m d : ℕ} (hmd : m < 2 * d) {L : ℝ} (hL : 0 ≤ L)
    {ε : ℕ → ℝ} (hε : ∀ n, 0 ≤ ε n) (hlim : Tendsto ε atTop (𝓝 0)) (J : ℕ → ℕ) :
    Tendsto (fun n => shellSum m d L (ε n) (J n)) atTop (𝓝 0) := by
  have h := ((hlim.rpow_const_nhds_zero (show (0 : ℝ) < 1 / 4 by norm_num)).mul_const
    (exp L)).div_const (1 - exp (-log 2 / 8))
  rw [zero_mul, zero_div] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h ?_
    (fun n => shellSum_le hmd hL (hε n) (J n))
  intro n
  exact Finset.sum_nonneg fun j _ => mul_nonneg (exp_pos _).le
    (le_min zero_le_one (mul_nonneg (hε n) (exp_pos _).le))

end

end GraphClustering
