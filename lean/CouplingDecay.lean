module

public import CouplingHorizon

/-! The logarithmic hypothesis of Lemma 22 and the allowed growing dimension. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Cycle
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Coupling

variable {P t v C L D α u η q R : ℝ} {n M : ℕ} {T : ℕ → ℝ}


def err (P α : ℝ) (T : ℕ → ℝ) (n : ℕ) :=
  cycleError (cutoff P (T n)) n ((log n)^α)

theorem err_pos (P α : ℝ) (T : ℕ → ℝ) (n : ℕ) : 0 ≤ err P α T n := by
  unfold err cycleError
  positivity

theorem err_bound (hP : 0 < P) (hT : Tendsto T atTop atTop)
    (h : ∀ᶠ n in atTop, T n ≤ log n/6) (α : ℝ) (j : ℕ) :
    ∀ᶠ n in atTop, err P α T n * (log n)^j ≤ exp (-(3/2)*reserve P (T n)) := by
  filter_upwards [cutoff_decay hP hT h (α*2+j),log_inf.eventually (eventually_gt_atTop 0)]
    with n hn hl
  rw [rpow_add hl,rpow_natCast,show α*2 = α*((2:ℕ) : ℝ) by norm_num,
    rpow_mul_natCast hl.le,mul_assoc _ _ ((log n)^j) |>.symm] at hn
  exact hn

theorem err_decay (hP : 0 < P) (hT : Tendsto T atTop atTop)
    (h : ∀ᶠ n in atTop, T n ≤ log n/6) (α : ℝ) (j : ℕ) :
    Tendsto (fun n => err P α T n * (log n)^j) atTop (𝓝 0) := by
  have ht := tendsto_exp_neg_atTop_nhds_zero.comp
    (((reserve_inf hP).comp hT).const_mul_atTop (by norm_num : (0:ℝ) < 3/2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards [log_inf.eventually (eventually_ge_atTop 0)] with n hn
    exact mul_nonneg (err_pos P α T n) (pow_nonneg hn _)
  simpa only [Function.comp_def,neg_mul] using err_bound hP hT h α j

theorem growth (hP : 0 < P) (C : ℝ) :
    ∀ᶠ t in atTop, C*eighth t ≤ reserve P t/4 := by
  filter_upwards [power_bound (4*C/P) (by norm_num : (1:ℝ)/8 < 1/4)] with t ht
  rw [div_mul_eq_mul_div,div_le_iff₀ hP] at ht
  unfold eighth reserve quarter
  linarith

end GraphClustering.Coupling
end
