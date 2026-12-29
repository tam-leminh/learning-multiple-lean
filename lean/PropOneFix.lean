module

public import PropOnePosterior
public import PropOneSplit
public import PropOneNullExpectation
public import GraphSampling
public import Mathlib.MeasureTheory.Integral.Average

/-! Fixing the auxiliary posterior draws and the additional independent matrix for sign recovery. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory GraphClustering.Degree GraphClustering.LocalLaw
open scoped Topology ENNReal RealInnerProductSpace Classical
open ProbabilityTheory GraphClustering.PairTest GraphClustering.Reference GraphClustering.Probe
open GraphClustering.Angular GraphClustering.Likelihood GraphClustering.PairCount
namespace GraphClustering.Recovery

variable {n p ℓ : ℕ} {δ T K H b y ε : ℝ} {P : Population ℓ}
variable {w v : E p} {g : Graph n} {a : Aux n ℓ} {x j : Draw n ℓ} {z t : Loads n}
variable {U : Set (Vertex n ℓ)}


/-- The probability of falling below the target overlap on the observed graph and features. -/
def miss (P : Population ℓ) (f : LoadingPath.Obs n p → Spins n) (a : ℝ) :=
  ((drawLaw P n p).prod (stdGaussian (Data n p))).real
    {w | overlap (marks w.1.2.1.1) (f (LoadingPath.oneRead P w)) < a}

private theorem choose_seed {X I Y : Type} [MeasurableSpace X] [MeasurableSpace I]
    [MeasurableSpace Y] {μ : Measure X} {σ : Measure I} {ν : Measure Y}
    [SFinite μ] [IsProbabilityMeasure σ] [IsFiniteMeasure ν]
    {G : X × I → Y} (hG : MeasurePreserving G (μ.prod σ) ν)
    {S : Set Y} (hs : MeasurableSet S) :
    ∃ i, μ.real {x | G (x,i) ∈ S} ≤ ν.real S := by
  have hm := hs.preimage hG.measurable
  obtain ⟨i,hi⟩ := exists_le_lintegral (μ := σ)
    (measurable_measure_prodMk_right (μ := μ) hm).aemeasurable
  rw [← Measure.prod_apply_symm hm,hG.measure_preimage hs.nullMeasurableSet] at hi
  exact ⟨i,ENNReal.toReal_mono (measure_ne_top ν S) hi⟩

private theorem join_seed {A B C : Type} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] {μ : Measure A} (ν : Measure B) {σ : Measure C}
    [SFinite μ] [SFinite ν] [SFinite σ] {G : A × C → A}
    (hG : MeasurePreserving G (μ.prod σ) μ) :
    MeasurePreserving (fun z : (A × B) × (C × B) => (G (z.1.1,z.2.1),z.1.2,z.2.2))
      ((μ.prod ν).prod (σ.prod ν)) (μ.prod (ν.prod ν)) := by
  have h₁ := (measurePreserving_prodAssoc (μ.prod ν) σ ν).symm _
  have h₂ := ((GraphSample.shuffle_preserving μ ν σ).prod (MeasurePreserving.id ν)).comp h₁
  have h₃ := (measurePreserving_prodAssoc (μ.prod σ) ν ν).comp h₂
  exact (hG.prod (MeasurePreserving.id (ν.prod ν))).comp h₃

abbrev PairDraw (n p ℓ : ℕ) := (E p × Vertex n ℓ) × Pair n p

def missSet (P : Population ℓ) (a : ℝ)
    (F : (Graph n × (Fin n → Fin ℓ)) → Pair n p → Spins n) : Set (PairDraw n p ℓ) :=
  {w | overlap (marks w.1.2.1.1)
    (F w.1.2.1.2 (w.2.1 + signal P w.1.1 w.1.2.1.1 w.1.2.2,w.2.2)) < a}

set_option maxHeartbeats 600000 in
theorem missSet_meas (P : Population ℓ) (a : ℝ)
    (F : (Graph n × (Fin n → Fin ℓ)) → Pair n p → Spins n)
    (hF : ∀ g, Measurable (F g)) : MeasurableSet (missSet P a F) := by
  have hs : Measurable (fun w : PairDraw n p ℓ => marks w.1.2.1.1) :=
    (measurable_of_countable marks).comp measurable_fst.snd.fst.fst
  have hg : Measurable (fun w : PairDraw n p ℓ => w.1.2.1.2) := measurable_fst.snd.fst.snd
  have hY : Measurable (fun w : PairDraw n p ℓ => w.2.1 + signal P w.1.1 w.1.2.1.1 w.1.2.2) :=
    (LoadingPath.measurable_oneRead P).snd.comp (measurable_fst.prodMk measurable_snd.fst)
  have hf : Measurable (Function.uncurry F) := measurable_from_prod_countable_right hF
  have ht := hf.comp (hg.prodMk (hY.prodMk measurable_snd.snd))
  exact measurableSet_lt ((measurable_of_countable
    (Function.uncurry (overlap (n := n)))).comp (hs.prodMk ht)) measurable_const

theorem fix_seed (P : Population ℓ) [NeZero ℓ] :
    ∀ᶠ n in atTop, ∀ (p : ℕ) (a : ℝ) (F : (Graph n × (Fin n → Fin ℓ)) → Pair n p → Spins n),
      (∀ g, Measurable (F g)) →
      ∃ f : LoadingPath.Obs n p → Spins n, Measurable f ∧ miss P f a ≤
        ((drawLaw P n p).prod (twoNoise n p)).real
          {w | overlap (marks w.1.2.1.1)
            (F w.1.2.1.2 (w.2.1 + signal P w.1.1 w.1.2.1.1 w.1.2.2,w.2.2)) < a} := by
  obtain ⟨δ,R,hδ,hη,_⟩ := P.common_box P
  filter_upwards [replace_preserving P,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (2*R^2/δ))] with n hr hn
  intro p a F hF
  have hv : IsProbabilityMeasure (Empirical.law P n) :=
    vertexLaw_prob hδ hη P.interaction.le hn (ν := P.b)
  have hd : IsProbabilityMeasure (drawLaw P n p) := by unfold drawLaw; infer_instance
  have hg : MeasurePreserving (fun z : (E p × Vertex n ℓ) × Table n ℓ =>
      (z.1.1,replaceAux (z.1.2,z.2)))
      ((drawLaw P n p).prod (tableLaw P n)) (drawLaw P n p) :=
    ((MeasurePreserving.id (stdGaussian (E p))).prod hr).comp
      (measurePreserving_prodAssoc _ _ _)
  obtain ⟨⟨t,Y⟩,ht⟩ := choose_seed (join_seed (stdGaussian (Data n p)) hg)
    (missSet_meas P a F hF)
  refine ⟨fun q => F (q.1,t q.1) (q.2,Y),?_,ht⟩
  exact measurable_from_prod_countable_right fun g =>
    (hF (g,t g)).comp (measurable_id.prodMk measurable_const)

end GraphClustering.Recovery
end
