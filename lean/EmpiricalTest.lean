module

public import EmpiricalLaw
public import Mathlib.Probability.Independence.Integration

/-! Bounded multipliers of the degree counts, including the observed loading moments. -/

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


structure Test (ℓ : ℕ) where
  val : Label ℓ → ℝ → ℝ
  cont : ∀ u, Continuous (val u)
  bound : ∀ u, ∀ t ∈ Set.Icc (0:ℝ) 2, |val u t| ≤ 8

def Test.avg (F : Test ℓ) (P : Population ℓ) (u : Label ℓ) := ∫ t, F.val u t ∂P.b u.1

def Test.atVertex (F : Test ℓ) (v : Vertex n ℓ) (i : Fin n) :=
  F.val (v.1.1 i) (v.2 i)

def deg (v : Vertex n ℓ) := degree v.1.2.1

def Test.stat (F : Test ℓ) (k : ℕ) (i : Fin n) (v : Vertex n ℓ) :=
  F.atVertex v i * hit k (deg v i)

theorem Test.avg_bound (F : Test ℓ) (P : Population ℓ) (u : Label ℓ) : |F.avg P u| ≤ 8 := by
  rw [Test.avg,← Real.norm_eq_abs]
  have ht : ∀ᵐ t ∂P.b u.1, ‖F.val u t‖ ≤ 8 := (P.support u.1).mono fun t ht =>
    by simpa only [Real.norm_eq_abs] using F.bound u t ht
  exact norm_integral_le_of_norm_le_const ht |>.trans_eq (by simp)

theorem Test.measurable (F : Test ℓ) (i : Fin n) : Measurable (fun v : Vertex n ℓ => F.atVertex v i) := by
  have hm : Measurable (fun z : Label ℓ × ℝ => F.val z.1 z.2) :=
    measurable_from_prod_countable_right fun u => (F.cont u).measurable
  exact hm.comp (show Measurable (fun v : Vertex n ℓ => (v.1.1 i,v.2 i)) by fun_prop)

theorem meas_deg : Measurable (deg (ℓ := ℓ) (n := n)) :=
  (measurable_of_finite Degree.degree).comp (measurable_fst.comp (measurable_snd.comp measurable_fst))

theorem Test.meas_stat (F : Test ℓ) (k : ℕ) (i : Fin n) :
    Measurable (F.stat k i) :=
  (F.measurable i).mul ((measurable_of_countable (hit k)).comp
    ((measurable_pi_apply i).comp meas_deg))

theorem Test.stat_bound (F : Test ℓ) (P : Population ℓ) (k : ℕ) (i : Fin n) :
    ∀ᵐ v ∂law P n, |F.stat k i v| ≤ 8 := by
  filter_upwards [vertexLaw_support P.η P.τ P.support] with v hv
  rw [stat,atVertex,hit]
  split
  · rw [mul_one]; exact F.bound _ _ (hv _)
  · norm_num

theorem Test.stat_integrable [NeZero ℓ] (F : Test ℓ) (h : Regime P n R)
    (k : ℕ) (i : Fin n) : Integrable (F.stat k i) (law P n) := by
  have := h.prob
  exact Integrable.of_bound (F.meas_stat _ _).aestronglyMeasurable 8
    ((F.stat_bound P k i).mono fun v hv => by simpa using hv)

theorem Test.product_integrable [NeZero ℓ] (F : Test ℓ) (h : Regime P n R)
    (k : ℕ) (i j : Fin n) :
    Integrable (fun v => F.stat k i v * F.stat k j v) (law P n) := by
  have := h.prob
  refine Integrable.of_bound ((F.meas_stat _ _).mul (F.meas_stat _ _)).aestronglyMeasurable
    (8*8) ?_
  filter_upwards [F.stat_bound P k i,F.stat_bound P k j] with v hi hj
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul hi hj (abs_nonneg _) (by norm_num)

theorem Test.stat_cond (F : Test ℓ) (P : Population ℓ) (k : ℕ) (i : Fin n)
    (x : Fin n → Label ℓ) (g : Graph n) (a : Fin n → Fin ℓ) :
    (∫ t, F.stat k i ((x,g,a),t) ∂loadingLaw P.b x) = term (F.avg P) k (x,g) i := by
  simp only [stat,atVertex,deg,loadingLaw,term,integral_mul_const]
  rw [integral_comp_eval (μ := fun j => P.b (x j).1) (i := i) (F.cont (x i)).aestronglyMeasurable]
  rfl

theorem Test.stat_pair (F : Test ℓ) (P : Population ℓ) (k : ℕ) (hij : i ≠ j)
    (x : Fin n → Label ℓ) (g : Graph n) (a : Fin n → Fin ℓ) :
    (∫ t, F.stat k i ((x,g,a),t)*F.stat k j ((x,g,a),t) ∂loadingLaw P.b x) =
      term (F.avg P) k (x,g) i * term (F.avg P) k (x,g) j := by
  let X := fun (i : Fin n) z => F.val (x i) z * hit k (Degree.degree g i)
  have hx (i : Fin n) : Measurable (X i) := (F.cont _).measurable.mul_const _
  have hi := iIndepFun_pi (μ := fun r => P.b (x r).1) (X := X) fun i => (hx i).aemeasurable
  rw [← F.stat_cond P k i x g a,← F.stat_cond P k j x g a]
  exact (hi.indepFun hij).integral_mul_eq_mul_integral
    ((hx i).comp (measurable_pi_apply i)).aestronglyMeasurable
    ((hx j).comp (measurable_pi_apply j)).aestronglyMeasurable

end GraphClustering.Empirical
end
