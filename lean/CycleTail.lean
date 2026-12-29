module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
Appendix P, Lean Lemma 22(ii). From the moment estimate (64), use an even
moment slightly below the ideal order. This allows a direct double
factorial estimate without an asymptotic remainder from Stirling's formula.
-/

@[expose] public section

open Real MeasureTheory Filter
open scoped Topology
namespace GraphClustering.Cycle

/-- The factor gained by replacing the base 2j+1 by 2j+3 absorbs one
factor of e in the induction. -/
private theorem odd_step (j : ℕ) :
    (2 * (j : ℝ) + 1) ^ (j + 1) * exp 1 ≤ (2 * (j : ℝ) + 3) ^ (j + 1) := by
  let z := 2 / (2 * (j : ℝ) + 1)
  have hz : 0 ≤ z := by unfold z; positivity
  have hlog : 1 ≤ (↑(j + 1) : ℝ) * log (1 + z) := by
    calc
      _ = (↑(j + 1) : ℝ) * (2 * z / (z + 2)) := by
        unfold z
        push_cast
        field_simp
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_log_one_add_of_nonneg hz) (by positivity)
  have h : exp 1 ≤ (1 + z) ^ (j + 1) := by
    rw [← log_pow] at hlog
    exact (le_log_iff_exp_le (by positivity)).mp hlog
  calc
    _ ≤ (2 * (j : ℝ) + 1) ^ (j + 1) * (1 + z) ^ (j + 1) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by
      rw [← mul_pow]
      congr 1
      unfold z
      field_simp
      ring

/-- A finite bound for (2j−1)!!, including the empty product at j = 0. -/
theorem odd_double_factorial_le (j : ℕ) :
    (Nat.doubleFactorial (2 * j - 1) : ℝ) ≤ (2 * (j : ℝ) + 1) ^ j * exp (-(j : ℝ)) := by
  induction j with
  | zero => norm_num [Nat.doubleFactorial]
  | succ j ih =>
    rw [show 2 * j.succ - 1 = 2 * j + 1 by omega, Nat.doubleFactorial_add_one]
    push_cast
    calc
      _ ≤ (2 * (j : ℝ) + 1) * ((2 * (j : ℝ) + 1) ^ j * exp (-(j : ℝ))) :=
        mul_le_mul_of_nonneg_left ih (by positivity)
      _ = ((2 * (j : ℝ) + 1) ^ (j + 1) * exp 1) * exp (-((j : ℝ) + 1)) := by
        rw [mul_assoc _ (exp 1), ← exp_add, show (1 : ℝ) + -(j + 1) = -(j : ℝ) by ring,
          pow_succ]
        ring
      _ ≤ _ := by
        rw [show 2 * ((j : ℝ) + 1) + 1 = 2 * j + 3 by ring]
        exact mul_le_mul_of_nonneg_right (odd_step j) (exp_pos _).le

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}
  {H K v y r : ℝ}

/-- (64) after bounding its prefactor uniformly by K up to even order H. -/
def EvenMomentBound (μ : Measure Ω) (X : Ω → ℝ) (H v K : ℝ) : Prop :=
  ∀ j : ℕ, 0 < j → 2 * (j : ℝ) ≤ H →
    Integrable (fun ω => |X ω| ^ (2 * j)) μ ∧
    (∫ ω, |X ω| ^ (2 * j) ∂μ) ≤ K * v ^ j * Nat.doubleFactorial (2 * j - 1)

/-- Markov at order 2j gives an exponent −j as soon as (2j+1)v ≤ y². -/
private theorem tail_at_order [IsProbabilityMeasure μ]
    (hm : EvenMomentBound μ X H v K) (hK : 1 ≤ K) (hv : 0 < v) (hy : 0 < y)
    {j : ℕ} (hj : 0 < j) (hh : 2 * (j : ℝ) ≤ H) (hvj : v * (2 * (j : ℝ) + 1) ≤ y ^ 2) :
    μ.real {ω | y ≤ |X ω|} ≤ K * exp (-(j : ℝ)) := by
  obtain ⟨hi, hb⟩ := hm j hj hh
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun _ => pow_nonneg (abs_nonneg _) _) hi (y ^ (2 * j))
  apply (mul_le_mul_iff_right₀ (show 0 < y ^ (2 * j) by positivity)).mp
  calc
    _ ≤ y ^ (2 * j) * μ.real {ω | y ^ (2 * j) ≤ |X ω| ^ (2 * j)} :=
      mul_le_mul_of_nonneg_left (measureReal_mono fun ω h => pow_le_pow_left₀ hy.le h _)
        (by positivity)
    _ ≤ K * v ^ j * Nat.doubleFactorial (2 * j - 1) := hmarkov.trans hb
    _ ≤ K * v ^ j * ((2 * (j : ℝ) + 1) ^ j * exp (-(j : ℝ))) :=
      mul_le_mul_of_nonneg_left (odd_double_factorial_le j) (by positivity)
    _ = (v * (2 * (j : ℝ) + 1)) ^ j * (K * exp (-(j : ℝ))) := by rw [mul_pow]; ring
    _ ≤ _ := by
      rw [pow_mul]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hvj _) (by positivity)

/-- Taking j = ⌊(r−1)/2⌋ avoids increasing the prescribed moment horizon.
The loss in the exponent is at most 3/2 even when no positive order fits. -/
private theorem tail_at_scale [IsProbabilityMeasure μ]
    (hm : EvenMomentBound μ X H v K) (hK : 1 ≤ K) (hv : 0 < v) (hy : 0 ≤ y)
    (hr : r ≤ H) (hrv : v * r ≤ y ^ 2) :
    μ.real {ω | y ≤ |X ω|} ≤ K * exp (3/2) * exp (-r/2) := by
  rw [mul_assoc, ← exp_add]
  by_cases hr3 : r ≤ 3
  · exact measureReal_le_one.trans (one_le_mul_of_one_le_of_one_le hK
      (one_le_exp_iff.mpr (by linarith)))
  let j := ⌊(r - 1) / 2⌋₊
  have hlo : (j : ℝ) ≤ (r - 1) / 2 := Nat.floor_le (by linarith)
  have hhi : (r - 1) / 2 < (j : ℝ) + 1 := Nat.lt_floor_add_one _
  have hj : 0 < j := Nat.cast_pos.mp (show 0 < (j : ℝ) by linarith)
  have hy' : 0 < y := by
    by_contra! h
    have hzero := le_antisymm h hy
    rw [hzero, zero_pow (by decide : 2 ≠ 0)] at hrv
    exact (mul_pos hv (show 0 < r by linarith)).not_ge hrv
  have hr' : v * (2 * (j : ℝ) + 1) ≤ y ^ 2 :=
    (mul_le_mul_of_nonneg_left (by linarith : 2 * (j : ℝ) + 1 ≤ r) hv.le).trans hrv
  exact (tail_at_order hm hK hv hy' hj (by linarith) hr').trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by linarith))

private theorem signed_tail_le [IsProbabilityMeasure μ]
    {σ : ℝ} (hσ : |σ| = 1) :
    μ.real {ω | y ≤ σ * X ω} ≤ μ.real {ω | y ≤ |X ω|} := by
  refine measureReal_mono ?_
  intro ω hω
  have hx := le_abs_self (σ * X ω)
  rw [abs_mul, hσ, one_mul] at hx
  exact le_trans hω hx

/-- Lemma 22(ii), (58), for either sign. The Gaussian exponent 1/2
is exact, and the prefactor is independent of the horizon and threshold. -/
theorem score_tail_gaussian [IsProbabilityMeasure μ]
    (hm : EvenMomentBound μ X H v K) (hK : 1 ≤ K) (hv : 0 < v)
    {σ : ℝ} (hσ : |σ| = 1) (hy : 0 ≤ y) (hyH : y ^ 2 / v ≤ H) :
    μ.real {ω | y ≤ σ * X ω} ≤ K * exp (3/2) * exp (-(y ^ 2) / (2 * v)) := by
  apply (signed_tail_le hσ).trans
  rw [show -(y ^ 2) / (2 * v) = -(y ^ 2 / v) / 2 by ring]
  exact tail_at_scale hm hK hv hy hyH (by rw [mul_div_cancel₀ _ hv.ne'])

/-- Lemma 22(ii), (59), for either sign. Choose r = 2y − v directly,
using v(2y − v) ≤ y². -/
theorem score_tail_exponential [IsProbabilityMeasure μ]
    (hm : EvenMomentBound μ X H v K) (hK : 1 ≤ K) (hv : 0 < v)
    {σ : ℝ} (hσ : |σ| = 1) (hy : 0 ≤ y) (hyH : 2 * y - v ≤ H) :
    μ.real {ω | y ≤ σ * X ω} ≤ K * exp (3/2) * exp (v / 2 - y) := by
  apply (signed_tail_le hσ).trans
  rw [show v / 2 - y = -(2 * y - v) / 2 by ring]
  exact tail_at_scale hm hK hv hy hyH (by nlinarith [sq_nonneg (v - y)])

/-- The unscaled hypothesis (64), including the correction proportional to h⁵ a.
Using the index j for even order h = 2j avoids real powers of v. -/
def ScoreMomentEstimate (μ : Measure Ω) (X : Ω → ℝ) (H v C a : ℝ) : Prop :=
  ∀ j : ℕ, 0 < j → 2 * (j : ℝ) ≤ H →
    Integrable (fun ω => |X ω| ^ (2 * j)) μ ∧
    (∫ ω, |X ω| ^ (2 * j) ∂μ) ≤
      (1 + C * (2 * (j : ℝ)) ^ 5 * a) * v ^ j * Nat.doubleFactorial (2 * j - 1)

private theorem uniform_moments {C a : ℝ}
    (hm : ScoreMomentEstimate μ X H v C a) (hv : 0 < v) (hC : 0 ≤ C) (ha : 0 ≤ a)
    (hsmall : C * H ^ 5 * a ≤ 1) : EvenMomentBound μ X H v 2 := by
  intro j hj hjH
  obtain ⟨hi, hb⟩ := hm j hj hjH
  refine ⟨hi, hb.trans ?_⟩
  have h := (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hjH 5) hC) ha).trans hsmall
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity)

/-- If a(log n)⁵ tends to zero, (64) through order 2 C₀ log n suffices
for both ranges in (58) and (59) with a single numerical prefactor.
The quantifiers after the eventual n allow the law, score, sign, variance
bound and threshold to depend on n or on the conditioning variables. -/
theorem score_tails_of_moments {C C₀ : ℝ} (hC : 0 ≤ C) (hC₀ : 0 < C₀)
    {a : ℕ → ℝ} (ha : Tendsto (fun n => a n * (log n) ^ 5) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, ∀ {A : Type*} [MeasurableSpace A] {P : Measure A}
      [IsProbabilityMeasure P] {S : A → ℝ} {v₀ y σ : ℝ},
      0 ≤ a n → 1 ≤ v₀ → ScoreMomentEstimate P S (2 * C₀ * log n) v₀ C (a n) →
      |σ| = 1 → 0 ≤ y →
      (y ^ 2 / v₀ ≤ C₀ * log n →
        P.real {ω | y ≤ σ * S ω} ≤ 2 * exp (3 / 2) * exp (-(y ^ 2) / (2 * v₀))) ∧
      (y ≤ C₀ * log n →
        P.real {ω | y ≤ σ * S ω} ≤ 2 * exp (3 / 2) * exp (v₀ / 2 - y)) := by
  have ht := ha.const_mul (C * (2 * C₀) ^ 5)
  rw [mul_zero] at ht
  filter_upwards [ht.eventually_le_const zero_lt_one, eventually_ge_atTop (1 : ℕ)] with n hsmall hn
  intro A _ P _ S v₀ y σ hnn hv hm hσ hy
  have hv' : 0 < v₀ := zero_lt_one.trans_le hv
  have hlog : 0 ≤ log n := Real.log_nonneg (by exact_mod_cast hn)
  have hpos : 0 ≤ C₀ * log n := mul_nonneg hC₀.le hlog
  have hu := uniform_moments hm hv' hC hnn (by
    rw [show C * (2 * C₀ * log n) ^ 5 * a n = C * (2 * C₀) ^ 5 * (a n * log n ^ 5) by ring]
    exact hsmall)
  constructor
  · intro h
    exact score_tail_gaussian hu (by norm_num) hv' hσ hy (by linarith)
  · intro h
    exact score_tail_exponential hu (by norm_num) hv' hσ hy (by linarith)

end GraphClustering.Cycle
