module
public import CycleScaleSearch
public import CycleMultiMoment
public import PairSignal

/-! The integer-rounded upper search horizon and the common error used
for all the scalar comparisons in Appendix I. -/
@[expose] public section
noncomputable section
open Real Filter Topology
namespace GraphClustering.Cycle

def roundedTime (n : ℕ) := log 2 * (⌈log n / log 2⌉₊ : ℝ) / 6
def searchHorizon (n : ℕ) := boundaryHorizon (roundedTime n)
def searchError (n : ℕ) := cycleError (4^searchHorizon n) n (log n)

theorem roundedTime_bounds (n : ℕ) :
    log n / 6 ≤ roundedTime n ∧ roundedTime n ≤ log n / 6 + log 2 := by
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hn : 0 ≤ log n := by
    rcases n.eq_zero_or_pos with h|h
    · simp [h]
    exact log_nonneg (by exact_mod_cast h)
  have h₁ := (div_le_iff₀ hl).mp (Nat.le_ceil (log n / log 2))
  have h₂ := (lt_div_iff₀ hl).mp
    (show (⌈log n / log 2⌉₊:ℝ) - 1 < log n / log 2 from
      sub_lt_iff_lt_add.mpr (Nat.ceil_lt_add_one (div_nonneg hn hl.le)))
  unfold roundedTime
  constructor <;> linarith

theorem searchHorizon_le (n : ℕ) :
    searchHorizon n ≤ testJ n + 1 := by
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hn : 0 ≤ log n := by
    rcases n.eq_zero_or_pos with h|h
    · simp [h]
    exact log_nonneg (by exact_mod_cast h)
  have he := roundedTime_bounds n
  have hp := Real.rpow_le_rpow (div_nonneg hn (by norm_num : (0:ℝ) ≤ 6)) he.1
    (by norm_num : (0:ℝ) ≤ 1 / 4)
  have hh := (div_lt_iff₀ hl).mp (Nat.lt_floor_add_one
    ((log n / 6 - (log n / 6) ^ (1/4 : ℝ)) / log 2))
  unfold searchHorizon testJ boundaryHorizon
  apply Nat.le_of_lt_succ
  refine (Nat.floor_lt' (by omega)).mpr ?_
  rw [div_lt_iff₀ hl]
  push_cast
  linarith only [hp,he.2,hh]

theorem searchError_decay :
    Tendsto (fun n => searchError n * (log n)^5) atTop (𝓝 0) := by
  have ht := (testM_decay 7).const_mul 4
  rw [mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hl := log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)
    unfold searchError cycleError
    positivity
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hl := log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)
  have hh : ((4^searchHorizon n : ℕ) : ℝ) ≤ (testM n:ℝ)*4 := by
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < (4:ℕ)) (searchHorizon_le n)).trans_eq
      (pow_succ 4 (testJ n))
  unfold searchError cycleError
  calc
    _ ≤ ((testM n:ℝ)*4) * (n:ℝ)^(-(1:ℝ)/3) * (log n)^2 * (log n)^5 := by gcongr
    _ = _ := by ring

theorem searchError_majorant {j n : ℕ} (hj : j ≤ searchHorizon n) :
    cycleError (4^j) n (log n) ≤ searchError n := by
  unfold searchError cycleError
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Nat.pow_le_pow_right (by decide) hj)) (by positivity)) (sq_nonneg _)

end GraphClustering.Cycle
end
