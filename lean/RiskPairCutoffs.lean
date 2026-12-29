module

public import RiskShellPrice

/-! Check the admissible score range for the retained restrictions at the recovery boundary. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Replicate GraphClustering.Interval GraphClustering.Cycle
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.BoundaryRisk

variable {m n p j J d : ℕ}
variable {b a T A C c B R F H K V W D Δ ε η ξ r L u : ℝ}


theorem cutoff_ready (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∀ᶠ n in atTop, Cutoffs 1 n 1 (Paired.cutoff b a) := by
  have ht := clock_inf (levels := fun _ => 1) tendsto_const_nhds
  filter_upwards [ht.eventually (eventually_ge_atTop 1),ht.eventually (eventually_ge_atTop b),
    ht.eventually (eventually_ge_atTop (2*a^2))] with n hT h₁ h₂
  intro j hj
  have h₀ := zero_le_one.trans hT
  have h₂' : (1:ℝ)/2 ≤ log 2 := by
    linarith [one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
  have hj' : (j:ℝ) ≤ 2 * clock 1 n := by
    have hx := mul_le_mul_of_nonneg_right (show (j:ℝ) ≤ last 1 n by
      exact_mod_cast (mem_Icc.mp hj).2) (zero_le_one.trans (by linarith : (1:ℝ) ≤ 2*log 2))
    linarith only [hx,last_scale hT,mul_le_mul_of_nonneg_left h₂' (Nat.cast_nonneg (α := ℝ) j)]
  have hv : ((j:ℝ)^(1/4:ℝ)) ^ 2 ≤ (j:ℝ) := by
    rw [← Real.rpow_mul_natCast (by positivity)]
    exact Real.rpow_le_self_of_one_le (by exact_mod_cast (mem_Icc.mp hj).1) (by norm_num)
  have h₃ : a*(j:ℝ)^(1/4:ℝ) ≤ clock 1 n := by
    apply le_of_sq_le_sq _ h₀
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_left (hv.trans hj') (sq_nonneg a)).trans ?_
    linarith only [mul_le_mul_of_nonneg_right h₂ h₀]
  rw [Paired.cutoff,one_mul,abs_le]
  exact ⟨by linarith only [hb,h₃],(sub_le_self _ (by positivity)).trans h₁⟩

theorem fixed_surcharge (m n : ℕ) (B A : ℝ) : surcharge m n B A 1 1 = 0 := by
  simp [surcharge,excess]

end GraphClustering.BoundaryRisk
end
