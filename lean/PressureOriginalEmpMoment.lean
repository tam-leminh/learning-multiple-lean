module
public import PressureOriginalEmpIntegral

/-! Weighted second moment over all degrees. A geometric weight makes
the Cauchy–Schwarz majorant summable, uniformly in the finite cutoff. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
namespace GraphClustering.Pressure.Original

open MeasureTheory Real Finset LocalLaw PairTest Filter
open scoped ENNReal Topology

variable {ℓ n : ℕ} {P : Population ℓ} {R K : ℝ}

def empPart (P : Population ℓ) (S : Finset ℕ) (v : Vertex n ℓ) :=
  ∑ k ∈ S, (1 + (k : ℝ))^2 * thresholdAbs P v k

def empSum : ℝ := ∑' k, Empirical.tail k

def empRisk (R : ℝ) : ℝ := 36 * Empirical.risk R * empSum^2

theorem empSum_pos : 0 < empSum :=
  lt_of_lt_of_le (show 0 < Empirical.tail 0 by norm_num [Empirical.tail,Pressure.scale])
    (Empirical.tail_summable.le_tsum 0 fun i _ => Empirical.tail_nonneg i)

theorem empRisk_pos (hR : 1 ≤ R) : 0 < empRisk R := by
  have := Empirical.risk_pos hR
  have := empSum_pos
  unfold empRisk
  positivity

theorem empPart_nonneg (P : Population ℓ) (S : Finset ℕ) (v : Vertex n ℓ) :
    0 ≤ empPart P S v :=
  sum_nonneg fun k _ => mul_nonneg (sq_nonneg _) (thresholdAbs_nn P v k)

theorem empPart_meas (P : Population ℓ) (n : ℕ) (S : Finset ℕ) :
    Measurable (empPart (n := n) P S) :=
  Finset.measurable_fun_sum _ fun k _ => (thresholdAbs_meas P n k).const_mul _

private def major (P : Population ℓ) (v : Vertex n ℓ) (k : ℕ) :=
  (1 + (k:ℝ))^2 / (3/4)^k * thresholdSq P v k

private theorem weight_le (k : ℕ) : (1 + (k:ℝ))^2 ≤ 2 * Pressure.scale k := by
  unfold Pressure.scale
  nlinarith [sq_nonneg ((k:ℝ)-1)]

private theorem total_le (S : Finset ℕ) :
    (∑ k ∈ S, (1 + (k:ℝ))^2 * (3/4)^k) ≤ 2 * empSum := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Empirical.tail_summable.sum_le_tsum S (fun i _ => Empirical.tail_nonneg i)) (by norm_num))
  rw [mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [Empirical.tail, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (weight_le k) (by positivity)

private theorem partial_sq (P : Population ℓ) (v : Vertex n ℓ) (S : Finset ℕ) :
    empPart P S v ^ 2 ≤ (6 * empSum) * ∑ k ∈ S, major P v k := by
  let f (k : ℕ) := (1+(k:ℝ))*√((3/4)^k)
  let g (k : ℕ) := (1+(k:ℝ))/√((3/4)^k) * thresholdAbs P v k
  have he (k : ℕ) : f k * g k = (1+(k:ℝ))^2 * thresholdAbs P v k := by
    unfold f g
    field_simp
  have hf : (∑ k ∈ S, (f k)^2) ≤ 2 * empSum := by
    simp only [f, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ ((3/4:ℝ)^_))]
    exact total_le S
  have hg (k : ℕ) : (g k)^2 ≤ 3 * major P v k := by
    unfold g
    rw [mul_pow, div_pow, Real.sq_sqrt (by positivity)]
    exact (mul_le_mul_of_nonneg_left (thresholdAbs_sq P v k) (by positivity)).trans_eq
      (by unfold major; ring)
  have hh := sum_mul_sq_le_sq_mul_sq S f g
  simp only [he] at hh
  refine (hh.trans (mul_le_mul hf (sum_le_sum fun k _ => hg k)
    (sum_nonneg fun _ _ => sq_nonneg _) (mul_nonneg (by norm_num) empSum_pos.le))).trans_eq ?_
  rw [← mul_sum]
  ring

private theorem major_integrable [NeZero ℓ] (h : Empirical.Regime P n R) (k : ℕ) :
    Integrable (fun v => major P v k) (Empirical.law P n) :=
  (thresholdSq_integrable h k).const_mul _

private theorem major_mean [NeZero ℓ] (h : Empirical.Regime P n R) (k : ℕ) :
    (∫ v, major P v k ∂Empirical.law P n) ≤
      6 * (Empirical.risk R / n) * Empirical.tail k := by
  have hr := Empirical.risk_pos h.valid.big
  have hp : ((2:ℝ)^k)⁻¹ ≤ ((3/4:ℝ)^k)^2 := by
    rw [← inv_pow, pow_right_comm]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) k
  have hi := thresholdSq_mean h k
  rw [div_eq_mul_inv (Empirical.risk R / n)] at hi
  have hb := hi.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hp (by positivity)) (by norm_num))
  unfold major
  rw [integral_const_mul]
  refine (mul_le_mul (div_le_div_of_nonneg_right (weight_le k) (by positivity)) hb
    (integral_nonneg fun _ => thresholdSq_nn _ _ _) (by unfold Pressure.scale; positivity)).trans_eq ?_
  unfold Empirical.tail
  field_simp
  ring

theorem empPart_integrable_sq [NeZero ℓ] (h : Empirical.Regime P n R) (S : Finset ℕ) :
    Integrable (fun v => empPart P S v ^ 2) (Empirical.law P n) := by
  have hi := (integrable_finsetSum S (fun k _ => major_integrable h k)).const_mul (6*empSum)
  refine hi.mono' ((empPart_meas P n S).pow_const 2).aestronglyMeasurable (ae_of_all _ fun v => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact partial_sq P v S

/-- Second moment of every partial sum, with the exact empirical weights
(1+k)² of the paper. -/
theorem empPart_second [NeZero ℓ] (h : Empirical.Regime P n R) (S : Finset ℕ) :
    (∫ v, empPart P S v ^ 2 ∂Empirical.law P n) ≤ empRisk R / n := by
  have hi := (integrable_finsetSum S (fun k _ => major_integrable h k)).const_mul (6*empSum)
  refine (integral_mono (empPart_integrable_sq h S) hi (fun v => partial_sq P v S)).trans ?_
  rw [integral_const_mul, integral_finsetSum _ (fun k _ => major_integrable h k)]
  have hu := sum_le_sum (s := S) fun k _ => major_mean h k
  rw [← mul_sum] at hu
  have hr := Empirical.risk_pos h.valid.big
  have hp := empSum_pos
  have ht : (∑ k ∈ S, Empirical.tail k) ≤ empSum :=
    Empirical.tail_summable.sum_le_tsum S (fun i _ => Empirical.tail_nonneg i)
  refine (mul_le_mul_of_nonneg_left (hu.trans (mul_le_mul_of_nonneg_left ht (by positivity)))
    (by positivity : 0 ≤ 6*empSum)).trans_eq ?_
  unfold empRisk
  ring

end GraphClustering.Pressure.Original
end
