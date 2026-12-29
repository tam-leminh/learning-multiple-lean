module

public import FewTail
public import ReplicateExperiment

/-! The event in the original sampling law and the observation it generates. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Replicate GraphClustering.Interval
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Few

variable {m n d j p : ℕ} {L b A c₀ l r V C ξ : ℝ} {levels ε : ℕ → ℝ}
variable {G X : Type} [MeasurableSpace G] [MeasurableSpace X] {P : Experiment G X n p}
variable {B : ℝ} {t : Probe.Design b B} {κ : ℕ → ℝ}


abbrev Draw (G X : Type) (m n p : ℕ) := (Fin m → G × X) × ArrayData m n p

def sampling (P : Experiment G X n p) (m : ℕ) :=
  (iid m P.source).prod (standard m n p)

def observe (P : Experiment G X n p) (z : Draw G X m n p) : View G m n p :=
  (ctx z.1,z.2 + means P.model (lat z.1))

def event (P : Experiment G X n p) (m : ℕ) (t : Probe.Design b B) (l A : ℝ) (κ : ℕ → ℝ) :
    Set (Draw G X m n p) :=
  {z | z.1 ∈ initialSet P.gate m ∧
    Pass t (testScale A n) P.model P.H (last l n) κ (ctx z.1) (lat z.1) z.2}

theorem sampling_prob (h : P.Kept m t l A ξ) : IsProbabilityMeasure (sampling P m) := by
  have := h.initial.prob
  unfold sampling iid
  infer_instance

theorem mctx : Measurable (ctx (m := m) (G := G) (X := X)) :=
  Measurable.of_eval fun i => (measurable_pi_apply i).fst

theorem mlat : Measurable (lat (m := m) (G := G) (X := X)) :=
  Measurable.of_eval fun i => (measurable_pi_apply i).snd

theorem mobserve : Measurable (observe P (m := m)) :=
  (mctx.comp measurable_fst).prodMk
    (measurable_snd.add ((mmeans P.model).comp (mlat.comp measurable_fst)))

variable [Fintype G] [MeasurableSingletonClass G]

theorem mpairPass (P : Experiment G X n p) (m : ℕ) (t : Probe.Design b B) (l A : ℝ) (κ : ℕ → ℝ) :
    MeasurableSet {z : Draw G X m n p |
      Pass t (testScale A n) P.model P.H (last l n) κ (ctx z.1) (lat z.1) z.2} := by
  have hm : Measurable (Function.uncurry (P.cut t l A κ (m := m))) :=
    measurable_from_prod_countable_right (good_restrict _ _ _ _ _ _)
  have hf : Measurable (fun z : Draw G X m n p => (ctx z.1,lat z.1,z.2)) :=
    (mctx.comp measurable_fst).prodMk ((mlat.comp measurable_fst).prodMk measurable_snd)
  have hi := (measurableSet_singleton (1:ℝ≥0∞)).preimage (hm.comp hf)
  convert hi using 1
  ext z
  simp [Function.uncurry,Experiment.cut,Replicate.restrict,Set.indicator]

theorem mevent (h : P.Kept m t l A ξ) (κ : ℕ → ℝ) : MeasurableSet (event P m t l A κ) := by
    have he : MeasurableSet (initialSet P.gate m) :=
      MeasurableSet.univ_pi (fun _ => h.initial.measurable)
    exact (he.preimage measurable_fst).inter (mpairPass P m t l A κ)

theorem event_marginal (h : P.Kept m t l A ξ) (κ : ℕ → ℝ)
    (F : View G m n p → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ o, P.likelihood t l A κ o * F o ∂reference P.context m n p) =
      ∫⁻ z in event P m t l A κ, F (observe P z) ∂sampling P m := by
  have he : MeasurableSet (initialSet P.gate m) :=
    MeasurableSet.univ_pi (fun _ => h.initial.measurable)
  have hm : Measurable (fun z : Draw G X m n p => F (observe P z)) :=
    hF.comp mobserve
  rw [h.marginal κ F hF,← lintegral_indicator he,← lintegral_indicator (mevent h κ),
    sampling,lintegral_prod _ (hm.indicator (mevent h κ)).aemeasurable]
  apply lintegral_congr
  intro v
  by_cases hv : v ∈ initialSet P.gate m
  · rw [Set.indicator_of_mem hv,latentTest]
    apply lintegral_congr
    intro Z
    simp [Experiment.cut,Replicate.restrict,event,Set.indicator,hv,observe]
  · simp [event,Set.indicator,hv]

end GraphClustering.Few
end
