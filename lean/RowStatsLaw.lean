module

public import RowStatsDegree

/-! Trade vertex-law integrals for finite averages of one marked graph. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.Inference GraphClustering.PairTest GraphClustering.Replicate GraphClustering.Cycle GraphClustering.LoadingPath GraphClustering.Empirical
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.RowStats

variable {ℓ n p m : ℕ} {P : Population ℓ} {F : Classes ℓ}
variable {δ R b l u v a c M K t : ℝ} {η : Param ℓ} {g : Cube.Given}
variable [NeZero ℓ] {i : Fin n} {h : Regime P n R}


def graph (v : Vertex n ℓ) := v.1.2.1

omit [NeZero ℓ] in
theorem graph_meas : Measurable (graph (n := n) (ℓ := ℓ)) :=
  measurable_fst.comp (measurable_snd.comp measurable_fst)

theorem graph_int (h : Regime P n R) (f : Graph n → ℝ) :
    Integrable (fun v => f (graph v)) (law P n) := by
  have := h.prob
  obtain ⟨M,hm⟩ := Finite.exists_le fun G => ‖f G‖
  exact Integrable.of_bound ((measurable_of_countable f).comp graph_meas).aestronglyMeasurable
    M (Eventually.of_forall fun v => hm _)

theorem graph_expect (h : Regime P n R) (f : Graph n → ℝ) :
    (∫ v, f (graph v) ∂law P n) = jointAvg P.η P.τ (fun _ => f) := by
  refine finite_sum P _ h _ ((measurable_of_countable f).comp graph_meas) (graph_int h f) ?_
  intro x G a
  simp [graph,loadingLaw]

theorem load_int (h : Regime P n R) (f : Graph n → ℝ) (i : Fin n) :
    Integrable (fun v => f (graph v) * v.2 i) (law P n) := by
  have := h.prob
  obtain ⟨M,hm⟩ := Finite.exists_le fun G => ‖f G‖
  refine Integrable.of_bound (((measurable_of_countable f).comp graph_meas).mul
    ((measurable_pi_apply i).comp measurable_snd)).aestronglyMeasurable (M*2) ?_
  filter_upwards [vertexLaw_support (n := n) P.η P.τ P.support] with v hv
  rw [norm_mul,Real.norm_eq_abs (v.2 i),abs_of_nonneg (hv i).1]
  exact mul_le_mul (hm _) (hv i).2 (hv i).1 ((norm_nonneg _).trans (hm (graph v)))

theorem load_expect (h : Regime P n R) (f : Graph n → ℝ) (i : Fin n) :
    (∫ v, f (graph v) * v.2 i ∂law P n) =
      jointAvg P.η P.τ (fun x G => f G * ∫ t, t ∂P.b (x i).1) := by
  refine finite_sum P _ h _ (((measurable_of_countable f).comp graph_meas).mul
    ((measurable_pi_apply i).comp measurable_snd)) (load_int h f i) ?_
  intro x G a
  simp only [loadingLaw,graph,integral_const_mul]
  exact congrArg (f G * ·) (integral_comp_eval (μ := fun j => P.b (x j).1) (i := i)
    (f := fun t => t) measurable_id.aestronglyMeasurable)

theorem load_one (h : Regime P n R) (i : Fin n) : (∫ v, v.2 i ∂law P n) = 1 := by
  have ha := load_expect h (fun _ => 1) i
  simp only [one_mul] at ha
  exact ha.trans ((mark_avg h i (fun u => ∫ t, t ∂P.b u)).trans P.mean_b)

theorem marked_one (h : Regime P n R) (i : Fin n) :
    (∫ v, degree (graph v) i * v.2 i ∂law P n) =
      ((n:ℝ)-1)/n * (P.D * (1+P.covariance)) := by
  rw [load_expect h (fun G => degree G i) i, marked_degree h i (fun u => ∫ t, t ∂P.b u)]
  simp only [avg,Population.covariance,← mul_assoc]
  ring

theorem degree_first (h : Regime P n R) (i : Fin n) :
    (∫ v, (degree (graph v) i : ℝ) ∂law P n) = ((n:ℝ)-1)/n * P.D := by
  rw [graph_expect h (fun G => degree G i)]
  simpa only [avg,mul_one,P.mean_a] using marked_degree h i (fun _ => 1)

theorem degree_second (h : Regime P n R) (i : Fin n) :
    (∫ v, (degree (graph v) i : ℝ)^2 ∂law P n) ≤ R^2 + R := by
  rw [graph_expect h (fun G => (degree G i : ℝ)^2)]
  exact degree_square h i

end GraphClustering.RowStats
end
