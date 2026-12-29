module

public import RowStatsLaw
public import RowStatsDirection

/-! Observed graph and feature statistics on the actual marginal law. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.Inference GraphClustering.PairTest GraphClustering.Replicate GraphClustering.Cycle GraphClustering.LoadingPath GraphClustering.Empirical
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.RowStats

variable {ℓ n p m : ℕ} {P : Population ℓ} {F : Classes ℓ}
variable {δ R b l u v a c M K t : ℝ} {η : Param ℓ} {g : Cube.Given}
variable [NeZero ℓ] {i : Fin n} {h : Regime P n R}


def rowSum (d : Graph n → Fin n → ℝ) (Y : Obs n p) := weighted (d Y.1) Y.2

omit [NeZero ℓ] in
theorem rowSum_meas (d : Graph n → Fin n → ℝ) :
    Measurable (rowSum (p := p) d) := by
  refine measurable_from_prod_countable_right fun G => ?_
  exact measurable_excess (fun e : Fin n × Fin p => d G e.1)

theorem draw_prob (h : Regime P n R) (p : ℕ) :
    IsProbabilityMeasure (Likelihood.drawLaw P n p) := by
  have := h.prob
  unfold Likelihood.drawLaw
  infer_instance

theorem one_prob (h : Regime P n R) (p : ℕ) : IsProbabilityMeasure (oneLaw P n p) := by
  have := draw_prob h p
  exact (Measure.isProbabilityMeasure_map_iff (measurable_oneRead P).aemeasurable).mpr
    inferInstance

theorem row_bound (h : Regime P n R) (hs : Probe.Side n p b) (d : Graph n → Fin n → ℝ) :
    Bound (oneLaw P n p) (rowSum d)
      (gain P n p * ∫ v, mix (d (graph v)) v.2 ∂law P n)
      (price P n p * ∫ v, normSum (d (graph v)) ∂law P n) := by
  have := h.prob
  let Z := stdGaussian (Angular.Data n p)
  let W := stdGaussian (Probe.E p)
  have ho : MeasurePreserving (oneRead P) ((W.prod (law P n)).prod Z) (oneLaw P n p) :=
    ⟨measurable_oneRead P,rfl⟩
  have ht := ho.comp (GraphSample.shuffle_preserving W Z (law P n))
  refine Bound.move (Y := rowSum d) ?_ ht (rowSum_meas d)
  rw [← integral_const_mul,← integral_const_mul]
  refine pool_right ((rowSum_meas d).comp ht.measurable)
    ((graph_int h (fun G => normSum (d G))).const_mul (price P n p)) ?_
  filter_upwards [vertexLaw_support (n := n) P.η P.τ P.support] with v hv
  exact direction_bound P hs v.1.1 hv (d (graph v))

def degrees (G : Graph n) (i : Fin n) : ℝ := degree G i

theorem degrees_sum (h : Regime P n R) :
    (∫ v, ∑ i, degrees (graph v) i ∂law P n) = ((n:ℝ)-1) * P.D := by
  rw [integral_finsetSum _ (fun i _ => graph_int h (fun G => degrees G i))]
  simp only [degrees,degree_first h,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hn := h.pos
  field_simp

theorem degrees_sq (h : Regime P n R) :
    (∫ v, normSum (degrees (graph v)) ∂law P n) ≤ n * (R^2+R) := by
  unfold normSum
  rw [integral_finsetSum _ (fun i _ => graph_int h (fun G => degrees G i ^ 2))]
  simpa only [degrees,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    sum_le_sum (s := univ) fun i _ => degree_second h i

theorem weighted_sum (h : Regime P n R) :
    (∫ v, mix (degrees (graph v)) v.2 ∂law P n) = ((n:ℝ)-1) * (P.D * (1+P.covariance)) := by
  unfold mix
  rw [integral_finsetSum _ (fun i _ => load_int h (fun G => degrees G i) i)]
  simp only [degrees,marked_one h,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hn := h.pos
  field_simp

theorem unweighted_sum (h : Regime P n R) :
    (∫ v, mix (fun _ => 1) v.2 ∂law P n) = (n:ℝ) := by
  unfold mix
  rw [integral_finsetSum _ (fun i _ => load_int h (fun _ => 1) i)]
  simp [load_one h]

theorem observed_graph (h : Regime P n R) (p : ℕ) :
    MeasurePreserving Prod.fst (oneLaw P n p) (Measure.map graph (law P n)) := by
  have := h.prob
  have ho : MeasurePreserving (oneRead P)
      ((Likelihood.drawLaw P n p).prod (stdGaussian (Angular.Data n p))) (oneLaw P n p) :=
    ⟨measurable_oneRead P,rfl⟩
  refine ⟨measurable_fst,?_⟩
  rw [← ho.map_eq,Measure.map_map measurable_fst ho.measurable]
  have hv : MeasurePreserving (fun v : (Probe.E p × Vertex n ℓ) × Angular.Data n p => v.1.2)
      ((Likelihood.drawLaw P n p).prod (stdGaussian (Angular.Data n p))) (law P n) :=
    measurePreserving_snd.comp measurePreserving_fst
  rw [← hv.map_eq,Measure.map_map graph_meas hv.measurable]
  rfl

end GraphClustering.RowStats
end
