module

public import ReplicateIntegral

/-! Time, exponential factors and shell constants in the moment estimates. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Probe GraphClustering.Angular
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Replicate

variable {m n p : ℕ}
variable {j J : ℕ} {T k u v D R C r Δ : ℝ} {κ : ℕ → ℝ}

def shellFactor (m j : ℕ) (k : ℝ) := exp (cycleTime m j/2 + k)

def core (m J : ℕ) (T k u : ℝ) := exp (m*T - cycleTime m J/2 + k + u)

def fineFactor (m n J : ℕ) (T k u : ℝ) := (1+T)^m * core m J T k u + ((n:ℝ)^2)⁻¹

structure Estimates (L : ℝ≥0∞) (m n J : ℕ) (Δ T : ℝ) (κ : ℕ → ℝ) (D R u : ℝ) : Prop where
  apart : 1/2 < Δ → L ≤ ENNReal.ofReal D
  shell : ∀ j, 1 ≤ j → j < J → spacing (j+1) < Δ → Δ ≤ spacing j →
    L ≤ ENNReal.ofReal (D * shellFactor m j (κ j))
  fine : Δ ≤ spacing J → L ≤ ENNReal.ofReal (R * fineFactor m n J T (κ J) u)

def shellConst (m : ℕ) (C r : ℝ) :=
  (2*gaussConst C r)^m * (1 + tailConst m 2 * exp m)

theorem shellConst_pos (m : ℕ) (hC : 0 < C) (hr : 0 < r) : 0 < shellConst m C r := by
  have := gaussConst_pos hC hr
  have := tailConst_pos m 2
  unfold shellConst
  positivity

theorem apart_bound (m : ℕ) (hC : 0 < C) (hr : 0 < r) :
    ENNReal.ofReal ((gaussConst C r / spacing 1)^m) * 1 ≤ ENNReal.ofReal (shellConst m C r) := by
  rw [mul_one]
  apply ENNReal.ofReal_le_ofReal
  have := gaussConst_pos hC hr
  have := tailConst_pos m 2
  rw [spacing,pow_one,div_inv_eq_mul,mul_comm]
  exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))

theorem spacing_one : spacing 1 = 1/2 := by norm_num [spacing]

theorem spacing_le (j : ℕ) : spacing j ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))

theorem pow_exp (x : ℝ) (m : ℕ) : (exp x)^m = exp (m*x) := (exp_natCast_mul m x).symm

theorem dyadic_growth (m j : ℕ) :
    ((2:ℝ)^j)^m ≤ exp m * exp (cycleTime m j) := by
  have he : (2:ℝ)^j = exp (j*log 2) := by
    rw [exp_natCast_mul,exp_log (by norm_num)]
  rw [he,pow_exp,← exp_add,exp_le_exp]
  linarith only [(cycleTime_bounds m j).1]

theorem cost_real (m j : ℕ) (k : ℝ) :
    cost m j k = ENNReal.ofReal (tailConst m 2 * exp (-cycleTime m j/2 + k)) := by
  rw [cost,ex,ENNReal.ofReal_mul (tailConst_pos m 2).le]

theorem shell_bound (m j : ℕ) (k : ℝ) (hC : 0 < C) (hr : 0 < r) :
    ENNReal.ofReal ((gaussConst C r / spacing (j+1))^m) * cost m j k ≤
      ENNReal.ofReal (shellConst m C r * shellFactor m j k) := by
  have hg := gaussConst_pos hC hr
  have ht := tailConst_pos m 2
  have := spacing_pos (j+1)
  rw [cost_real,← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have he : gaussConst C r / spacing (j+1) = 2*gaussConst C r * 2^j := by
    rw [spacing,div_inv_eq_mul,pow_succ]
    ring
  rw [he,mul_pow,shellConst,shellFactor]
  calc
    _ ≤ ((2*gaussConst C r)^m * (exp m * exp (cycleTime m j))) *
        (tailConst m 2 * exp (-cycleTime m j/2 + k)) := by
      gcongr
      exact dyadic_growth m j
    _ = (2*gaussConst C r)^m * (tailConst m 2 * exp m) * exp (cycleTime m j/2 + k) := by
      have ha : exp (cycleTime m j/2+k) =
          exp (cycleTime m j)*exp (-cycleTime m j/2+k) := by
        rw [← exp_add]
        congr 1
        ring
      rw [ha]
      ring
    _ ≤ _ := by gcongr; linarith

theorem core_pos (m J : ℕ) (T k u : ℝ) : 0 < core m J T k u := exp_pos _

theorem fine_pos (m n J : ℕ) (hT : 0 ≤ T) (k u : ℝ) : 0 < fineFactor m n J T k u := by
  unfold fineFactor core
  positivity

theorem exp_core (m J : ℕ) (T k u : ℝ) :
    (exp T)^m * exp u * exp (-cycleTime m J/2 + k) = core m J T k u := by
  rw [pow_exp,← exp_add,← exp_add,core]
  congr 1
  ring

theorem fine_negative (m n J : ℕ) (k : ℝ) (hT : 0 ≤ T) (hu : 0 ≤ u)
    (hC : 0 < C) (hr : 0 < r) (hR : (gaussConst C r)^m * tailConst m 2 ≤ R) :
    ENNReal.ofReal ((gaussConst C r / exp (-T))^m) * cost m J k ≤
      ENNReal.ofReal (R * fineFactor m n J T k u) := by
  have hg := gaussConst_pos hC hr
  have ht := tailConst_pos m 2
  rw [cost_real,← ENNReal.ofReal_mul (by positivity),exp_neg,div_inv_eq_mul]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = (gaussConst C r)^m * tailConst m 2 * core m J T k 0 := by
      rw [← exp_core,exp_zero,mul_pow]
      ring
    _ ≤ R * fineFactor m n J T k u := by
      apply mul_le_mul hR _ (core_pos _ _ _ _ _).le ((by positivity :
        0 ≤ (gaussConst C r)^m * tailConst m 2).trans hR)
      unfold fineFactor
      refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
      refine le_trans ?_ (le_mul_of_one_le_left (core_pos _ _ _ _ _).le
        (one_le_pow₀ (le_add_of_nonneg_right hT)))
      exact exp_le_exp.mpr (by linarith)


end GraphClustering.Replicate
end
