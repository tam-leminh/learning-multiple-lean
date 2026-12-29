module

public import Mathlib.Probability.BrownianMotion.Basic

/-! Approximating a continuous path on grids which omit the right endpoint. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Reflection


variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {X W : ℝ≥0 → Ω → ℝ} {T s t : ℝ≥0} {n k j : ℕ} {a b : ℝ}


def node (T : ℝ≥0) (n k : ℕ) := T * k / (n+1)

theorem node_cast (T : ℝ≥0) (n k : ℕ) :
    (node T n k : ℝ) = T * (k:ℝ) / ((n:ℝ)+1) := by simp [node]

theorem node_mono (T : ℝ≥0) (n : ℕ) : Monotone (node T n) := by
  intro j k hj
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj)
    (by positivity)) (by positivity)

theorem node_lt (hT : 0 < T) (hk : k ≤ n) : node T n k < T := by
  rw [← NNReal.coe_lt_coe,node_cast,div_lt_iff₀ (by positivity)]
  exact mul_lt_mul_of_pos_left (lt_add_of_le_of_pos (by exact_mod_cast hk) zero_lt_one)
    (NNReal.coe_pos.mpr hT)

theorem node_prev (hk : 0 < k) :
    dist (node T n k) (node T n (k-1)) = T * (1 / ((n:ℝ)+1)) := by
  rw [NNReal.dist_eq,node_cast,node_cast,Nat.cast_sub hk,Nat.cast_one,
    ← sub_div,show (T:ℝ) * k - T * (k-1) = T by ring,abs_of_nonneg (by positivity)]
  ring

theorem mesh_approx (hT : 0 < T) (ht : t ≤ T) :
    ∃ k : ℕ → ℕ, (∀ n, k n ≤ n) ∧ Tendsto (fun n => node T n (k n)) atTop (𝓝 t) := by
  let k (n : ℕ) := ⌊(t:ℝ) * n / T⌋₊
  have hpos := NNReal.coe_pos.mpr hT
  have hle := NNReal.coe_le_coe.mpr ht
  refine ⟨k,fun n => Nat.floor_le_of_le ((div_le_iff₀ hpos).mpr ?_),?_⟩
  · rw [mul_comm (n:ℝ)]
    exact mul_le_mul_of_nonneg_right hle (by positivity)
  have hlim : Tendsto (fun n : ℕ => (t:ℝ) - (t+T) * (1 / ((n:ℝ)+1))) atTop (𝓝 (t:ℝ)) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
      ((t:ℝ)+T) |>.const_sub (t:ℝ)
  rw [← NNReal.tendsto_coe]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlim tendsto_const_nhds ?_ ?_
  · intro n
    have h : (t:ℝ) * n < ((k n:ℝ)+1) * T :=
      (div_lt_iff₀ hpos).mp (Nat.lt_floor_add_one _)
    dsimp only
    rw [node_cast,le_div_iff₀ (by positivity)]
    have e : (1 / ((n:ℝ)+1)) * ((n:ℝ)+1) = 1 := one_div_mul_cancel (by positivity)
    rw [sub_mul,mul_assoc _ (1/_) _,e]
    linarith
  · intro n
    have h : (k n:ℝ) * T ≤ (t:ℝ) * n := (le_div_iff₀ hpos).mp (Nat.floor_le (by positivity))
    dsimp only
    rw [node_cast,div_le_iff₀ (by positivity)]
    linarith [t.coe_nonneg]

end GraphClustering.Reflection
end
