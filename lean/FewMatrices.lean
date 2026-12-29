module

public import FewGate

/-! Weight matrices throughout the graph prior, including normalization before imposing the gate. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Replicate GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.Cube GraphClustering.PairTest GraphClustering.Interval GraphClustering.Path
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Few

variable {ℓ : ℕ} {i j : Fin ℓ} {g : Given} {P : Population ℓ} {U : Set (Coords ℓ)}
variable {z : Point i j g} {r K a u δ T δ₀ B₀ B₁ B₂ l D c η b : ℝ} {m n p : ℕ}
variable {h : Region P a u U z r K}


theorem craw (η : Param ℓ) (d : Path.Data n) (L : ℕ) :
    Continuous fun e : Triple ℓ => Path.raw d L (fromTriple η e) := by
  refine continuous_matrix fun v w => ?_
  simp only [raw_entry,fromTriple,Degree.avg,paths,Matrix.of_apply]
  by_cases hw : v = w
  · simp only [ite_eq_left hw]
    fun_prop
  · simp only [ite_eq_right hw]
    fun_prop

theorem mnormalized : Measurable (normalized (n := n)) := by
  have hz : Continuous (Z (n := n)) :=
    (continuous_id.pow 2).matrix_trace.div_const _
  exact hz.measurable.sqrt.inv.smul measurable_id

theorem mgraphH (h : Region P a u U z r K) (l B₂ : ℝ) (o : Likelihood.Visible n ℓ) :
    Measurable fun x => graphH (h.pop l x) B₂ o := by
  rcases o with _|⟨G,w⟩
  · exact measurable_const
  simp only [graphH,Option.elim,graphMat,h.eta]
  exact continuous_operator.measurable.comp (mnormalized.comp
    ((craw P.η (fromGraph P.η G w) (Basis.walkCutoff n B₂)).measurable.comp (mtriple h l)))

theorem graph_weights [NeZero ℓ] (e : Limits h δ T δ₀ B₀ B₁ B₂)
    (hl : 1/2 ≤ l) (hu : l ≤ 2) {x : Point i j g} (hx : x ∈ Cube.cube z r)
    (b D c η : ℝ) (n p : ℕ) :
    Weights (graph h l n p δ T B₁ B₂ D c η x) (graphBound b δ T D) := by
  rintro ⟨(_|⟨G,w⟩),v⟩ hv
  · exact False.elim hv
  have ha : ((v.2.1,G,w),v.2.2) ∈ graphSet (h.pop l x) n δ T B₁ B₂ D c η := hv.2
  rw [graphSet,Likelihood.chosen,dite_eq_left (e.range hl hu x)] at ha
  obtain ⟨hh,hs,_⟩ := graph_mixed (e.pair hl hu hx hx)
    ((e.graph l x).trans e.mid.le) ha.1
  refine ⟨hh,?_⟩
  let W := graphH (h.pop l x) B₂ (some (G,w))
  let X := graphX v.2.1 v.2.2
  change Probe.tr (W^4)/n ≤ graphBound b δ T D
  exact le_trans (by linarith only [hs,norm_nonneg (W X),norm_nonneg ((W^2) X)] :
    Probe.tr (W^4)/n ≤ 2 + Path.momentCap D (1/2)) (graph_limits b δ T D).2.2.2

theorem graph_process [NeZero ℓ] (e : Limits h δ T δ₀ B₀ B₁ B₂)
    (hl : 1/2 ≤ l) (hu : l ≤ 2) (hn : 12*Reference.cap δ T ≤ n) (D c η : ℝ) (p : ℕ) :
    Process (graph h l n p δ T B₁ B₂ D c η) := by
  have hp : 0 < l := by linarith
  have hr := e.range hl hu
  have hv (x : Point i j g) : Empirical.Regime (h.pop l x) n (Reference.cap δ T) :=
    ⟨(hr x).valid,hn⟩
  obtain ⟨hs,hs'⟩ := msource h l (fun x => (hv x).prob) p
  refine ⟨hs,hs',fun o => mgate h hp hr B₁ B₂ D c η o p,?_,
    fun o => minitial h hp hr B₁ B₂ D c η o p,msignal_joint h l n p,measurable_snd.fst,
    fun o => mgraphH h l B₂ o⟩
  intro o
  exact mproduct (measurable_const (a := stdGaussian (Probe.E p))) (mmark h l o)

end GraphClustering.Few
end
