module

public import EmpiricalMoment

/-! Variance and mean absolute errors with summable degree dependence. -/

@[expose] public section
noncomputable section
open Finset Filter Real GraphClustering.Degree
open scoped Topology ContDiff Classical
namespace GraphClustering.Empirical

variable {n ℓ : ℕ} {η : Param ℓ} {τ δ R C : ℝ} {s t : ℂ}
open MeasureTheory GraphClustering.LocalLaw GraphClustering.PairTest GraphClustering.Path
open scoped ENNReal
variable {i j : Fin n} {P : Population ℓ} {k : ℕ}
open ProbabilityTheory


def Test.error (F : Test ℓ) (P : Population ℓ) (k : ℕ) (v : Vertex n ℓ) :=
  ∑ i, F.center P k i v

def risk (R : ℝ) := 64 * exp R + 80*64*budget R

theorem risk_pos (h : 1 ≤ R) : 0 < risk R := by
  have := budget_pos h
  unfold risk
  positivity

theorem Test.meas_error (F : Test ℓ) (P : Population ℓ) (k : ℕ) :
    Measurable (F.error (n := n) P k) :=
  Finset.measurable_fun_sum _ fun i _ => (F.meas_stat k i).sub_const _

theorem Test.error_eq (F : Test ℓ) (P : Population ℓ) (k : ℕ) (v : Vertex n ℓ) :
    F.error P k v = Pressure.slice (deg v) (F.atVertex v) k - n*F.rate P k := by
  simp only [error,center,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    Pressure.slice,stat,hit,mul_ite,mul_one,mul_zero]

theorem Test.integrable_error [NeZero ℓ] (F : Test ℓ) (h : Regime P n R) (k : ℕ) :
    Integrable (F.error P k) (law P n) := by
  have := h.prob
  exact integrable_finsetSum _ fun i _ => (F.stat_integrable h k i).sub (integrable_const _)

theorem Test.error_square (F : Test ℓ) (P : Population ℓ) (k : ℕ) (v : Vertex n ℓ) :
    F.error P k v ^ 2 = ∑ i, ∑ j, F.center P k i v * F.center P k j v := by
  rw [error,sq,sum_mul_sum]

theorem Test.integrable_square [NeZero ℓ] (F : Test ℓ) (h : Regime P n R) (k : ℕ) :
    Integrable (fun v => F.error P k v^2) (law P n) := by
  simp_rw [F.error_square]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    F.integrable_product h k i j

theorem Test.variance [NeZero ℓ] (F : Test ℓ) (h : Regime P n R) (k : ℕ) :
    ∫ v, F.error P k v^2 ∂law P n ≤ risk R*n/2^k := by
  simp_rw [F.error_square]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ =>
    F.integrable_product h k i j))]
  refine le_trans (b := ∑ i : Fin n, ∑ j : Fin n, ((if i = j then 64*(exp R/2^k) else 0) +
    80*(pairBudget R n/2^k))) (sum_le_sum fun i _ => ?_) ?_
  · rw [integral_finsetSum _ (fun j _ => F.integrable_product h k i j)]
    exact sum_le_sum fun j _ => F.cov_bound h k i j
  · simp only [sum_add_distrib,Fintype.sum_ite_eq, sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,risk,pairBudget]
    have hn := h.pos
    field_simp
    exact le_of_eq (by ring)

theorem Test.absolute_error [NeZero ℓ] (F : Test ℓ) (h : Regime P n R) (k : ℕ) :
    ∫ v, |F.error P k v| ∂law P n ≤ (risk R+1)*√n*(3/4)^k := by
  have := h.prob
  have hn := h.pos
  let a := √n*(3/4)^k
  have ha : 0 < a := by unfold a; positivity
  have hh : risk R*n/2^k ≤ risk R*a^2 := by
    unfold a
    rw [mul_pow,Real.sq_sqrt (by positivity),pow_right_comm,
      div_eq_mul_inv,← inv_pow]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num : (2:ℝ)⁻¹ ≤
      (3/4)^2) k) (mul_nonneg (risk_pos h.valid.big).le (by positivity))
  have hu : a * (∫ v, |F.error P k v| ∂law P n) ≤
      (∫ v, F.error P k v^2 ∂law P n) + a^2 := by
    rw [← integral_const_mul]
    have he : (∫ _v, a^2 ∂law P n) = a^2 := by simp
    nth_rw 1 [← he]
    rw [← integral_add (F.integrable_square h k) (integrable_const _)]
    refine integral_mono ((F.integrable_error h k).abs.const_mul _)
      ((F.integrable_square h k).add (integrable_const _)) fun v => ?_
    nlinarith [sq_abs (F.error P k v),sq_nonneg (a-|F.error P k v|)]
  rw [mul_assoc]
  apply le_of_mul_le_mul_left _ ha
  change _ ≤ a*((risk R+1)*a)
  linarith only [hu,(F.variance h k).trans hh]

end GraphClustering.Empirical
end
