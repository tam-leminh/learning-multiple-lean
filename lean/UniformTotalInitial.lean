module

public import UniformTotalFive
public import ShortSearchOutput
public import UniformTotalModel

/-! Uniform risk on the initial segment. A single vertex has no sampled
edges. At every larger size below the cutoff the enlarged tolerance
already covers the entire covariance range of the model. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real
open scoped ENNReal
namespace GraphClustering.UniformTotal

open Inference LocalLaw GraphSample
variable {n N p ℓ : ℕ} {F : Classes ℓ} {l C : ℝ}

/-- The factor of the separation constant in the hypothesis. -/
def rate (n : ℕ) : ℝ := (log n/n)^(1/3:ℝ)

theorem rate_nonneg (hn : 0 < n) : 0 ≤ rate n := by
  have h : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  exact Real.rpow_nonneg (div_nonneg (Real.log_nonneg h) (Nat.cast_nonneg n)) _

theorem covers_unit (hn : 2 ≤ n) : 1 ≤ (n:ℝ)^2 * √(rate n) := by
  have h₂ : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn' : (0:ℝ) < n := by linarith
  have hi := Real.log_le_sub_one_of_pos (inv_pos.mpr hn')
  rw [Real.log_inv,← one_div] at hi
  have hh : 1/(n:ℝ) ≤ 1/2 :=
    div_le_div_of_nonneg_left zero_le_one (by norm_num) h₂
  have hl : 1/(n:ℝ) ≤ log n := by linarith
  have hx : 0 < log n/n := div_pos (lt_of_lt_of_le (by positivity) hl) hn'
  have hx' : log n/n ≤ 1 :=
    div_le_one_of_le₀ ((Real.log_le_sub_one_of_pos hn').trans (by linarith)) hn'.le
  have hr : log n/n ≤ √(rate n) := by
    rw [rate,Real.sqrt_eq_rpow,← Real.rpow_mul hx.le]
    exact (Real.rpow_one _).symm.le.trans
      (Real.rpow_le_rpow_of_exponent_ge hx hx' (by norm_num))
  calc
    1 ≤ (n:ℝ)*log n := (div_le_iff₀' hn').mp hl
    _ = (n:ℝ)^2 * (log n/n) := by field_simp
    _ ≤ (n:ℝ)^2 * √(rate n) := mul_le_mul_of_nonneg_left hr (sq_nonneg _)

theorem one_prob (P : Population ℓ) (hP : P ∈ F.atLevel l) (p : ℕ) :
    IsProbabilityMeasure (GraphSample.law P 1 1 p) :=
  observed_probability P hP (valid_one P) 1 p

theorem full_accuracy (P : Population ℓ) (hP : P ∈ F.atLevel l) (hn : 0 < n)
    (e : Estimator (GraphSample.Data 1 n p)) (z : e.seed) (hC : 0 < C)
    (h : N ≤ n → IsProbabilityMeasure (law P 1 n p) ∧
      failure (law P 1 n p) e P.covariance (C*√(rate n)) ≤ ENNReal.ofReal (C/(n:ℝ)^2)) :
    1-enlarge C N/(n:ℝ)^2 ≤
      success (law P 1 n p) (extend N n e z) P.covariance (enlarge C N*√(rate n)) ∧
    failure (law P 1 n p) (extend N n e z) P.covariance (enlarge C N*√(rate n)) ≤
      ENNReal.ofReal (enlarge C N/(n:ℝ)^2) := by
  obtain ⟨hs,hf⟩ := extend_accuracy _ e z hn hC (Real.sqrt_nonneg _) h
  refine ⟨hs,?_⟩
  by_cases hN : N ≤ n
  · exact hf (h hN).1
  by_cases he : n = 1
  · subst n
    exact hf (one_prob P hP p)
  have hsize : 2 ≤ n := by omega
  have hc : (n:ℝ)^2 ≤ enlarge C N :=
    (pow_le_pow_left₀ (by positivity) (show (n:ℝ) ≤ N by exact_mod_cast (lt_of_not_ge hN).le) 2).trans
      (le_add_of_nonneg_left hC.le)
  have hh := (ShortSearch.covariance_le P).trans ((covers_unit hsize).trans
    (mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _)))
  have ht (w : GraphSample.Data 1 n p × e.seed) :
      |(extend N n e z).output w - P.covariance| ≤ enlarge C N*√(rate n) := by
    rw [(no_draw e z (lt_of_not_ge hN)).2 w,zero_sub,abs_neg]
    exact hh
  have hem : {w | enlarge C N*√(rate n) < |(extend N n e z).output w - P.covariance|} = ∅ :=
    Set.eq_empty_of_forall_notMem fun w => not_lt_of_ge (ht w)
  rw [GraphSample.failure,hem,measure_empty]
  exact bot_le

end GraphClustering.UniformTotal
end
