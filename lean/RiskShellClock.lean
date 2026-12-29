module

public import RiskPairIntegral

/-! Early scales absorb the Gaussian comparison error. Later scales pay for the same power of time from the decreasing boundary. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Replicate GraphClustering.Interval GraphClustering.Cycle
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.BoundaryRisk

variable {m n p j J d : ℕ}
variable {b a T A C c B R F H K V W D Δ ε η ξ r L u : ℝ}


def TimeReady (m : ℕ) (a T : ℝ) := 1 ≤ T ∧ 4*(8 + m + a) ≤ T ^ (1/8:ℝ)

theorem time_ready (m : ℕ) (a : ℝ) :
    ∀ᶠ n in atTop, TimeReady m a (clock 1 n) := by
  have ht := clock_inf (levels := fun _ => 1) tendsto_const_nhds
  have hr := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/8)).comp ht
  exact (ht.eventually (eventually_ge_atTop 1)).and
    (hr.eventually (eventually_ge_atTop (4*(8+m+a))))

theorem early_time (ha : 0 ≤ a) (ht : TimeReady m a T)
    (hj : (j:ℝ) ≤ T^(1/8:ℝ)) :
    log T + cycleTime m j/2 + a * (j:ℝ)^(1/4:ℝ) ≤ T^(1/4:ℝ)/4 := by
  have hT := zero_le_one.trans ht.1
  have h8 : 0 ≤ T^(1/8:ℝ) := by positivity
  have h4 : T^(1/4:ℝ) = T^(1/8:ℝ) * T^(1/8:ℝ) := by
    rw [← sq,← rpow_mul_natCast hT]
    norm_num
  have hl := log_le_rpow_div hT (by norm_num : (0:ℝ) < 1/8)
  have hu : cycleTime m j ≤ m * T^(1/8:ℝ) := by
    refine (cycleTime_bounds m j).2.trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (mul_le_of_le_one_right (by positivity) ?_).trans hj
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have he : (j:ℝ)^(1/4:ℝ) ≤ T^(1/8:ℝ) :=
    (Real.rpow_le_rpow (by positivity) hj (by norm_num)).trans
      (Real.rpow_le_self_of_one_le (Real.one_le_rpow ht.1 (by norm_num)) (by norm_num))
  rw [h4]
  linarith only [hl,hu,mul_le_mul_of_nonneg_left he ha,
    mul_le_mul_of_nonneg_right ht.2 h8,mul_nonneg (Nat.cast_nonneg (α := ℝ) m) h8]

theorem later_time (ha : 32 ≤ a) (ht : 1 ≤ T) (hj : T^(1/8:ℝ) ≤ (j:ℝ)) :
    log T ≤ a * (j:ℝ)^(1/4:ℝ) := by
  have hT := zero_le_one.trans ht
  have hl := log_le_rpow_div hT (by norm_num : (0:ℝ) < 1/32)
  have he : T^(1/32:ℝ) ≤ (j:ℝ)^(1/4:ℝ) := by
    refine le_trans ?_ (Real.rpow_le_rpow (by positivity) hj (by norm_num))
    rw [← Real.rpow_mul hT]
    norm_num
  linarith only [hl,he,mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ (j:ℝ)^(1/4:ℝ))]

end GraphClustering.BoundaryRisk
end
