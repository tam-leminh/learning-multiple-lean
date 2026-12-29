module

public import EmpiricalBias

/-! Single-vertex and two-vertex bounds after centring at the Poisson target. -/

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


def Test.center (F : Test ℓ) (P : Population ℓ) (k : ℕ) (i : Fin n) (v : Vertex n ℓ) :=
  F.stat k i v - F.rate P k

theorem Test.integrable_product [NeZero ℓ] (F : Test ℓ) (h : Regime P n R)
    (k : ℕ) (i j : Fin n) :
    Integrable (fun v => F.center P k i v * F.center P k j v) (law P n) := by
  have := h.prob
  have hm (i : Fin n) : Measurable (F.center P k i) := (F.meas_stat _ _).sub_const _
  refine Integrable.of_bound ((hm i).mul (hm j)).aestronglyMeasurable (16*16) ?_
  have hu : |F.rate P k| ≤ 8 := target_bound h.valid F P k
  filter_upwards [F.stat_bound P k i,F.stat_bound P k j] with v hi hj
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul ((abs_sub _ _).trans (by linarith)) ((abs_sub _ _).trans (by linarith))
    (abs_nonneg _) (by norm_num)

theorem Test.cov_formula [NeZero ℓ] (F : Test ℓ) (h : Regime P n R)
    (k : ℕ) (i j : Fin n) :
    ∫ v, F.center P k i v * F.center P k j v ∂law P n =
    (∫ v, F.stat k i v * F.stat k j v ∂law P n) - (F.rate P k)^2 -
      F.rate P k*((∫ v, F.stat k i v ∂law P n) - F.rate P k) -
      F.rate P k*((∫ v, F.stat k j v ∂law P n) - F.rate P k) := by
  have := h.prob
  have hu := F.product_integrable h k i j
  have hi := (F.stat_integrable h k i).const_mul (F.rate P k)
  have hj := (F.stat_integrable h k j).const_mul (F.rate P k)
  have he (v : Vertex n ℓ) : F.center P k i v * F.center P k j v =
      F.stat k i v * F.stat k j v - F.rate P k*F.stat k i v -
        F.rate P k*F.stat k j v + F.rate P k ^2 := by unfold center; ring
  simp_rw [he]
  rw [integral_add ((hu.sub' hi).sub' hj) (integrable_const _),integral_sub (hu.sub' hi) hj,
    integral_sub hu hi,integral_const_mul,integral_const_mul,integral_const,probReal_univ,one_smul]
  ring

theorem Test.diagonal [NeZero ℓ] (F : Test ℓ) (h : Regime P n R) (k : ℕ) (i : Fin n) :
    (∫ v, F.stat k i v * F.stat k i v ∂law P n) ≤
      64 * (exp R/2^k + pairBudget R n/2^k) := by
  have hh := (unit ℓ).bias h k i
  rw [unit_rate] at hh
  refine le_trans (b := ∫ v, 64 * (unit ℓ).stat k i v ∂law P n) ?_ ?_
  · refine integral_mono_ae (F.product_integrable h _ _ _)
      (((unit ℓ).stat_integrable h k i).const_mul _) ?_
    filter_upwards [F.stat_bound P k i] with v hv
    by_cases he : deg v i = k
    · have hu : (unit ℓ).stat k i v = 1 := by simp [stat,unit,atVertex,hit,he]
      rw [hu,← sq]
      nlinarith [sq_abs (F.stat k i v),abs_nonneg (F.stat k i v)]
    · simp [stat,hit,he]
  · rw [integral_const_mul]
    linarith only [(abs_le.mp hh).2,mass_tail h.valid k]

theorem Test.cov_bound [NeZero ℓ] (F : Test ℓ) (h : Regime P n R)
    (k : ℕ) (i j : Fin n) :
    (∫ v, F.center P k i v * F.center P k j v ∂law P n) ≤
      (if i = j then 64*(exp R/2^k) else 0) + 80*(pairBudget R n/2^k) := by
  have hu : |F.rate P k| ≤ 8 := target_bound h.valid F P k
  have hv (a : Fin n) := (abs_le.mp (show |F.rate P k *
      ((∫ v, F.stat k a v ∂law P n) - F.rate P k)| ≤ 8 * (pairBudget R n/2^k) by
    rw [abs_mul]
    exact mul_le_mul hu (F.bias h k a) (abs_nonneg _) (by norm_num))).1
  rw [F.cov_formula h]
  split
  · rename_i he
    subst j
    linarith only [F.diagonal h k i,hv i,sq_nonneg (F.rate P k)]
  · rename_i he
    have ht := (abs_le.mp (F.bias_pair h k he)).2
    have hb := budget_pos h.valid.big
    have hp : 0 ≤ pairBudget R n/2^k := by unfold pairBudget; positivity
    have hh := div_le_self hp (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := k))
    linarith only [hv i,hv j,ht,hh,hp]

end GraphClustering.Empirical
end
