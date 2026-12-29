module

public import RiskIntervalsSeries
public import EarlyThreshold
public import ReplicateHorizon

/-! At the last scale the negative quarter power absorbs the clock deficit and every fixed polynomial. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory
open scoped Classical Topology ENNReal NNReal RealInnerProductSpace ProbabilityTheory
namespace GraphClustering.RiskIntervals

open Replicate GraphClustering.Interval

variable {m d J n : ℕ} {a T H R V ε γ : ℝ}

theorem horizon_quarter (hT : 16 ≤ T) :
    T^(1/4:ℝ) ≤ 2 * (boundaryHorizon T : ℝ)^(1/4:ℝ) := by
  have ht : 1 ≤ T := by linarith
  have h : T^(1/4:ℝ) ≤ T/2 := by
    refine le_trans (Real.rpow_le_rpow_of_exponent_le ht
      (show (1/4:ℝ) ≤ 1/2 by norm_num)) ?_
    rw [← Real.sqrt_eq_rpow]
    exact sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  have he := Early.endpoint T
  rw [s] at he
  have hJ : T ≤ 16 * (boundaryHorizon T : ℝ) := by
    have hj := Nat.cast_nonneg (α := ℝ) (boundaryHorizon T)
    linarith only [mul_le_mul_of_nonneg_left h2 hj,he,h2,h,hT]
  refine (Real.rpow_le_rpow (by linarith) hJ (by norm_num : (0:ℝ) ≤ 1/4)).trans_eq ?_
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 16) (Nat.cast_nonneg _)]
  congr 1
  rw [show (16:ℝ) = 2^4 by norm_num,← Real.rpow_natCast_mul (by norm_num : 0 ≤ (2:ℝ))]
  norm_num

theorem last_exponent (hm : m = 2*d) (ha : 100 + 8*(m:ℝ) ≤ a) (hT : 16 ≤ T) :
    let J := boundaryHorizon T
    m*T - cycleTime m J/2 - d*s J + Paired.cutoff 0 a J ≤ -T^(1/4:ℝ) := by
  let J := boundaryHorizon T
  have ht : 1 ≤ T := by linarith
  have hm' : (m:ℝ) = 2*d := by exact_mod_cast hm
  have hs : m*s J - m ≤ cycleTime m J := (cycleTime_bounds m J).1
  have hl : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have he : T - T^(1/4:ℝ) ≤ s J + 1 := (Early.endpoint T).trans (by gcongr)
  have hj : T^(1/4:ℝ) ≤ 2 * (J:ℝ)^(1/4:ℝ) := horizon_quarter hT
  have hj' := Real.one_le_rpow ht (by norm_num : (0:ℝ) ≤ 1/4)
  have hn := Nat.cast_nonneg (α := ℝ) m
  dsimp only [Paired.cutoff]
  linarith only [mul_le_mul_of_nonneg_right ha
    (Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) J) (1/4:ℝ)),hj,hj',hs,
    mul_le_mul_of_nonneg_left he hn,mul_le_mul_of_nonneg_left hj hn,
    mul_le_mul_of_nonneg_left hj' hn,congrArg (fun x : ℝ => x*s J) hm']

theorem last_small (hm : m = 2*d) (ha : 100 + 8*(m:ℝ) ≤ a) :
    Tendsto (fun T : ℝ => T * lastTerm m d (boundaryHorizon T) T
      (Paired.cutoff 0 a (boundaryHorizon T)) 0) atTop (𝓝 0) := by
  have ht := tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)
  have hd := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
    (4*((m+1:ℕ):ℝ)) 1 zero_lt_one).comp ht).const_mul ((2:ℝ)^m)
  rw [mul_zero] at hd
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hd ?_ ?_
  · filter_upwards [eventually_ge_atTop 0] with T hT
    exact mul_nonneg hT (last_pos _ _ _ hT _ _).le
  filter_upwards [eventually_ge_atTop (16:ℝ)] with T hT
  have ht' : (0:ℝ) < T := by linarith
  have he := Real.exp_le_exp.mpr (last_exponent hm ha hT)
  simp only [Function.comp_apply,neg_mul,one_mul,lastTerm,exp_zero,mul_one]
  rw [← Real.rpow_mul ht'.le,show (1/4:ℝ)*(4*((m+1:ℕ):ℝ)) = ((m+1:ℕ):ℝ) by ring,
    Real.rpow_natCast,pow_succ]
  have hp := pow_le_pow_left₀ (by positivity : 0 ≤ 1+T)
    (show 1+T ≤ 2*T by linarith) m
  exact (mul_le_mul_of_nonneg_left (mul_le_mul hp he (exp_pos _).le (by positivity))
    ht'.le).trans_eq (by rw [mul_pow]; ring)

theorem time_inf : Tendsto (clock 1) atTop atTop :=
  clock_inf (levels := fun _ => 1) tendsto_const_nhds

theorem negligible : Tendsto (fun n : ℕ => clock 1 n * ((n:ℝ)^2)⁻¹) atTop (𝓝 0) := by
  have hr : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hr ?_ ?_
  · filter_upwards [time_inf.eventually (eventually_ge_atTop 0)] with n hn
    exact mul_nonneg hn (by positivity)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hp : 0 < (n:ℝ) := by positivity
  have hh : clock 1 n ≤ n := by linarith [clock_bound hn 1,log_le_sub_one_of_pos hp]
  exact (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ ((n:ℝ)^2)⁻¹)).trans_eq
    (by field_simp)

theorem last_budget (hm : m = 2*d) (ha : 100 + 8*(m:ℝ) ≤ a) (R V : ℝ) (hγ : 0 < γ) :
    ∀ᶠ n : ℕ in atTop, R*V * (lastTerm m d (last 1 n) (clock 1 n)
      (Paired.cutoff 0 a (last 1 n)) 0 + ((n:ℝ)^2)⁻¹) ≤ γ/(clock 1 n) := by
  have hu := (((last_small hm ha).comp time_inf).add negligible).const_mul (R*V)
  rw [zero_add,mul_zero] at hu
  filter_upwards [hu.eventually_le_const hγ,
    time_inf.eventually (eventually_gt_atTop 0)] with n hn ht
  rw [le_div_iff₀ ht]
  simp only [Function.comp_apply,← mul_add] at hn
  rw [mul_assoc,mul_comm _ (clock 1 n)]
  exact hn

end GraphClustering.RiskIntervals
end
