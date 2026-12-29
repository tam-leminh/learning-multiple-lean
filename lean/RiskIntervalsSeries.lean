module

public import IntervalEstimate
public import PairedSurvivalCoupling
public import ShortGaussianClock

/-! At the critical replicate count the spatial entropy cancels. The remaining series vanishes with the tolerance. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory
open scoped Classical Topology ENNReal NNReal RealInnerProductSpace ProbabilityTheory
namespace GraphClustering.RiskIntervals

open Replicate GraphClustering.Interval

variable {m d J n : ℕ} {a T H R V ε γ : ℝ}

theorem cutoff_zero (a : ℝ) : Paired.cutoff 0 a 0 = 0 := by
  simp [Paired.cutoff]

theorem critical_summable (ha : 100 ≤ a) :
    Summable (fun j : ℕ => exp (Paired.cutoff 0 a j)) := by
  have hs : Summable (fun j : ℕ => exp (Paired.cutoff 0 a (j+1))) := by
    refine Summable.of_nonneg_of_le (fun _ => (exp_pos _).le) ?_
      ((summable_nat_add_iff 1).mpr ShortGaussian.price_sum)
    intro j
    refine le_trans (exp_le_exp.mpr ?_) (ShortGaussian.penalty_price _)
    have hp := ShortGaussian.penalty_small (Nat.succ_pos j)
    have hm := mul_le_mul_of_nonneg_right ha
      (Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) (j+1)) (1/4:ℝ))
    unfold Paired.cutoff
    linarith
  exact (summable_nat_add_iff 1).mp hs

theorem critical_term (hm : m = 2*d) (j : ℕ) (k ε : ℝ) :
    Interval.term m d j k ε = exp k * min 1 (ε * exp (s j)) := by
  have h : (m:ℝ)/2 = d := by rw [hm]; push_cast; ring
  simp [Interval.term,h]

theorem small_series (hm : m = 2*d) (ha : 100 ≤ a) (hγ : 0 < γ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ J : ℕ,
      (∑ j ∈ range J, Interval.term m d j (Paired.cutoff 0 a j) ε) ≤ γ := by
  let z (j : ℕ) := exp (Paired.cutoff 0 a j)
  have hz : Summable z := critical_summable ha
  obtain ⟨N,hN⟩ := (hz.hasSum.tendsto_sum_nat.eventually_const_le
    (show (∑' j, z j) - γ/2 < ∑' j, z j by linarith)).exists
  let A := ∑ j ∈ range N, z j * exp (s j)
  have hA : 0 ≤ A := sum_nonneg fun _ _ => mul_nonneg (exp_pos _).le (exp_pos _).le
  let ε := min 1 ((γ/2) / (1+A))
  have hp : 0 < ε := by unfold ε; positivity
  refine ⟨ε,hp,min_le_left _ _,?_⟩
  intro J
  let f (j : ℕ) := Interval.term m d j (Paired.cutoff 0 a j) ε
  have he : ε * (1+A) ≤ γ/2 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hfront : (∑ j ∈ range N, f j) ≤ γ/2 := by
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
      hp.le).trans he)
    unfold A
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    unfold f z
    rw [critical_term hm,mul_left_comm ε]
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) (exp_pos _).le
  have hrest : (∑ j ∈ range J, f (N+j)) ≤ γ/2 := by
    have htot := hz.sum_le_tsum (range (N+J)) (fun _ _ => (exp_pos _).le)
    rw [sum_range_add] at htot
    refine le_trans (sum_le_sum (g := fun j => z (N+j)) ?_) ?_
    · intro j _
      unfold f z
      rw [critical_term hm]
      exact mul_le_of_le_one_right (exp_pos _).le (min_le_left _ _)
    linarith only [hN, htot]
  refine le_trans (sum_le_sum_of_subset_of_nonneg
    (range_mono (Nat.le_add_left J N)) (fun i _ _ => (term_pos m d i _ hp).le)) ?_
  rw [sum_range_add]
  exact (add_le_add hfront hrest).trans_eq (add_halves γ)

end GraphClustering.RiskIntervals
end
