module

public import ReplicateInitial
public import Lemma25

/-! The finite visible context and latent law in the graph experiment. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.PairTest GraphClustering.Reference GraphClustering.Probe GraphClustering.Angular GraphClustering.Likelihood
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Replicate

variable {m n p : ℕ}
variable {ℓ : ℕ} {δ T K H C d ε : ℝ} {P Q : Population ℓ}
variable {U V A : Set (Vertex n ℓ)} {hU : MeasurableSet U} {hV : MeasurableSet V}

abbrev Hidden (n p ℓ : ℕ) := E p × Mark n ℓ

def graphContext (P : Population ℓ) (n : ℕ) : Measure (Visible n ℓ) :=
  ∑ o, Likelihood.weight P o • Measure.dirac o

instance probContext [NeZero ℓ] (P : Population ℓ) (n : ℕ) :
    IsProbabilityMeasure (graphContext P n) := by
  constructor
  simp only [graphContext,sum_apply,smul_apply,smul_eq_mul,measure_univ,mul_one,weight_one]

theorem same_context (h : Q.η = P.η) (n : ℕ) : graphContext Q n = graphContext P n := by
  simp only [graphContext,Likelihood.weight,h]

theorem context_int (P : Population ℓ) {F : Visible n ℓ → ℝ≥0∞} (h : F none = 0) :
    (∫⁻ o, F o ∂graphContext P n) = shared P (fun g a => F (some (g,a))) := by
  rw [graphContext,lintegral_finsetSum_measure,Fintype.sum_option,Fintype.sum_prod_type]
  simp only [lintegral_smul_measure,smul_eq_mul,lintegral_dirac,h,mul_zero,zero_add,
    Likelihood.weight,Option.elim,shared,graphMean,mul_assoc,mul_sum]

theorem context_base (P : Population ℓ) (n p : ℕ) :
    (graphContext P n).prod (stdGaussian (Data n p)) = Likelihood.base P n p := by
  ext s hs
  rw [← lintegral_indicator_one hs,← lintegral_indicator_one hs,
    lintegral_prod _ (measurable_one.indicator hs).aemeasurable,
    graphContext,Likelihood.base,lintegral_finsetSum_measure,lintegral_finsetSum_measure]
  refine sum_congr rfl fun o _ => ?_
  rw [lintegral_smul_measure,lintegral_dirac,lintegral_smul_measure,
    lintegral_map (measurable_one.indicator hs)
      (show Measurable (fun Y : Data n p => (o,Y)) from measurable_const.prodMk measurable_id)]

def graphMark (P : Population ℓ) (o : Visible n ℓ) :=
  postLaw P (o.elim 0 (fun q => degree q.1))

def graphEvent (U : Set (Vertex n ℓ)) (H : ℝ) (p : ℕ) :
    Set (Visible n ℓ × Hidden n p ℓ) :=
  {r | r.1.elim False fun q => Keep U H q.1 q.2 r.2.1 r.2.2.1 r.2.2.2}

theorem mgraphEvent (hU : MeasurableSet U) (H : ℝ) (p : ℕ) :
    MeasurableSet (graphEvent U H p) := by
  unfold graphEvent
  rw [measurableSet_setOfPred]
  apply measurable_from_prod_countable_right
  rintro (_ | ⟨g,a⟩)
  · exact measurable_const
  · apply measurableSet_setOfPred.mp
    exact (mradial measurable_fst H).inter
      (hU.preimage ((measurable_snd.fst.prodMk measurable_const).prodMk measurable_snd.snd))

def graphWeight (P : Population ℓ) (U : Set (Vertex n ℓ)) (H : ℝ)
    (o : Visible n ℓ) (x : Hidden n p ℓ) :=
  (graphEvent U H p).indicator (fun r => r.1.elim 0 (fun q => graphMult P q.1 r.2.2.1)) (o,x)

theorem mgraphWeight (P : Population ℓ) (hU : MeasurableSet U) (H : ℝ) (o : Visible n ℓ) :
    Measurable (graphWeight P U H (p := p) o) := by
  have hm : Measurable (fun r : Visible n ℓ × Hidden n p ℓ =>
      r.1.elim 0 (fun q => graphMult P q.1 r.2.2.1)) :=
    (measurable_of_countable (fun r : Visible n ℓ × Draw n ℓ =>
      r.1.elim 0 (fun q => graphMult P q.1 r.2))).comp
      (measurable_fst.prodMk measurable_snd.snd.fst)
  exact (hm.indicator (mgraphEvent hU H p)).comp (measurable_const.prodMk measurable_id)

theorem mgraphSignal (P : Population ℓ) :
    Measurable (fun x : Hidden n p ℓ => signal P x.1 x.2.1 x.2.2) := by
  have hm : Measurable (fun x : Draw n ℓ × Hidden n p ℓ => signal P x.2.1 x.1 x.2.2.2) :=
    measurable_from_prod_countable_right fun j => msignal P j measurable_fst measurable_snd.snd
  change Measurable ((fun x : Draw n ℓ × Hidden n p ℓ => signal P x.2.1 x.1 x.2.2.2) ∘
    fun t : Hidden n p ℓ => (t.2.1,t))
  exact hm.comp (measurable_snd.fst.prodMk measurable_id)

def network [NeZero ℓ] (P : Population ℓ) (hU : MeasurableSet U) (H : ℝ) (p : ℕ) :
    Model (Visible n ℓ) (Hidden n p ℓ) n p where
  μ := fun o => (stdGaussian (E p)).prod (graphMark P o)
  prob := by intro; unfold graphMark; infer_instance
  a := graphWeight P U H
  ma := mgraphWeight P hU H
  M := fun x => signal P x.1 x.2.1 x.2.2
  mM := mgraphSignal P
  w := Prod.fst
  mw := measurable_fst

def encode (r : E p × Vertex n ℓ) : Visible n ℓ × Hidden n p ℓ :=
  (some r.2.1.2,r.1,r.2.1.1,r.2.2)

theorem mencode : Measurable (encode (p := p) (n := n) (ℓ := ℓ)) :=
  ((measurable_of_countable (fun r : Graph n × Aux n ℓ => some r)).comp
    measurable_snd.fst.snd).prodMk
    (measurable_fst.prodMk (measurable_snd.fst.fst.prodMk measurable_snd.snd))

def graphSource (P : Population ℓ) (n p : ℕ) := (drawLaw P n p).map encode

instance graphMark_prob [NeZero ℓ] (P : Population ℓ) (o : Visible n ℓ) :
    IsProbabilityMeasure (graphMark P o) := by unfold graphMark; infer_instance

theorem graph_calibration [NeZero ℓ] (s : Large δ T K n) (h : Range P δ T)
    (hU : MeasurableSet U) (H : ℝ) {F : Visible n ℓ × Hidden n p ℓ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ o, ∫⁻ x, (network P hU H p).a o x * F (o,x) ∂(network P hU H p).μ o
      ∂graphContext P n) = ∫⁻ r in graphEvent U H p, F r ∂graphSource P n p := by
  have hm := mgraphEvent hU H p
  have hn (x : Hidden n p ℓ) : (network P hU H p).a none x = 0 :=
    by simp [network,graphWeight,Set.indicator,graphEvent]
  rw [← lintegral_indicator hm,graphSource,lintegral_map (hF.indicator hm) mencode,
    draw_int s h (u := fun v => (graphEvent U H p).indicator F (encode v))
      ((hF.indicator hm).comp mencode),context_int P (F := fun o =>
        ∫⁻ x, (network P hU H p).a o x * F (o,x) ∂(network P hU H p).μ o) (by simp [hn])]
  refine congrArg (shared P) (funext fun g => funext fun a => ?_)
  have hT : Measurable (fun x : Hidden n p ℓ =>
      (network P hU H p).a (some (g,a)) x * F (some (g,a),x)) :=
    ((network P hU H p).ma _).mul (hF.comp (measurable_const.prodMk measurable_id))
  refine (lintegral_prod _ hT.aemeasurable).trans ?_
  apply lintegral_congr
  intro w
  apply lintegral_congr
  intro j
  by_cases hu : Keep U H g a w j.1 j.2 <;>
    simp [network,graphWeight,Set.indicator,graphEvent,encode,hu]

theorem initial25 [NeZero ℓ] {h : Range P δ T} (s : Large δ T K n)
    (hu : Guarantee h A U ε C p) :
    Initial (graphContext P n) (network P hu.restricted.measurable (radius ε) p)
      (graphSource P n p) (graphEvent U (radius ε) p) ε := by
  have := hu.prob
  have hm := mgraphEvent hu.restricted.measurable (radius ε) p
  refine ⟨?_,hm,?_,?_,fun _ hf => graph_calibration s h _ _ hf⟩
  · exact ⟨by rw [graphSource,Measure.map_apply mencode MeasurableSet.univ,
      Set.preimage_univ,measure_univ]⟩
  · rw [graphSource,Measure.map_apply mencode hm]
    exact hu.retained
  · intro o x hx
    by_contra h'
    exact hx (by simp [network,graphWeight,h'])


end GraphClustering.Replicate
end
