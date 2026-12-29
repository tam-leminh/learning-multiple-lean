module

public import CouplingExtend

/-! A coupling of arbitrary random elements controlling the mismatch of two specified images. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Cycle
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Coupling

variable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
variable {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
variable {U : α → γ} {V : β → γ}


def differ (U : α → γ) (V : β → γ) := {z : α × β | U z.1 ≠ V z.2}

theorem differ_measurable [MeasurableEq γ] (hU : Measurable U) (hV : Measurable V) :
    MeasurableSet (differ U V) :=
  (measurableSet_eq_fun (hU.comp measurable_fst) (hV.comp measurable_snd)).compl

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem shrink {ρ : Measure (α × β)} (h : Joint μ ν ρ) {δ : Type*} [MeasurableSpace δ]
    {f : α → δ} (hf : Measurable f) :
    Joint (μ.map f) ν (ρ.map fun z => (f z.1,z.2)) := by
  have hm : Measurable (fun z : α × β => (f z.1,z.2)) :=
    (hf.comp measurable_fst).prodMk measurable_snd
  constructor
  · rw [← h.left,Measure.fst,Measure.fst,Measure.map_map measurable_fst hm,
      Measure.map_map hf measurable_fst]
    rfl
  · rw [Measure.snd,Measure.map_map measurable_snd hm]
    exact h.right

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem pull_left (hU : Measurable U)
    {ρ : Measure (α × β)} (h : Joint μ ν ρ) :
    ρ.map (fun z => U z.1) = μ.map U := by
  rw [← h.left,Measure.fst,Measure.map_map hU measurable_fst]
  rfl

theorem image_joint [StandardBorelSpace α] [Nonempty α] [StandardBorelSpace β] [Nonempty β]
    [MeasurableEq γ] (μ : Measure α) [IsProbabilityMeasure μ] (ν : Measure β)
    [IsProbabilityMeasure ν] (hU : Measurable U) (hV : Measurable V) :
    ∃ ρ, Joint μ ν ρ ∧ ρ (differ U V) ≤ ENNReal.ofReal (eventTV (μ.map U) (ν.map V)) := by
  let _ : IsProbabilityMeasure (μ.map U) :=
    (Measure.isProbabilityMeasure_map_iff hU.aemeasurable).mpr inferInstance
  let _ : IsProbabilityMeasure (ν.map V) :=
    (Measure.isProbabilityMeasure_map_iff hV.aemeasurable).mpr inferInstance
  obtain ⟨w,hw,hd⟩ := match_exists (μ.map U) (ν.map V)
  let _ := hw.prob
  obtain ⟨a,ha,hx⟩ := extend (μ := w) (ν := μ) measurable_fst hU hw.left
  let _ := ha.prob
  have hb : Measurable (fun x : (γ × γ) × α => x.1.2) := measurable_snd.comp measurable_fst
  obtain ⟨b,hb',hy⟩ := extend (μ := a) (ν := ν) hb hV
    ((pull_left measurable_snd ha).trans hw.right)
  have hq := shrink hb' measurable_snd
  change Joint (Measure.snd a) ν _ at hq
  rw [ha.right] at hq
  refine ⟨_,hq,?_⟩
  have hf : Measurable (fun r : ((γ × γ) × α) × β => (r.1.2,r.2)) :=
    (measurable_snd.comp measurable_fst).prodMk measurable_snd
  have hx' : ∀ᵐ z ∂b, z.1.1.1 = U z.1.2 :=
    ae_of_ae_map (p := fun z : (γ × γ) × α => z.1.1 = U z.2) measurable_fst.aemeasurable
      (by change ∀ᵐ z ∂b.fst, z.1.1 = U z.2; rwa [hb'.left])
  have hw' : b.map (fun z => z.1.1) = w := (pull_left measurable_fst hb').trans ha.left
  have hm : Measurable (fun z : ((γ × γ) × α) × β => z.1.1) :=
    measurable_fst.comp measurable_fst
  refine le_trans ?_ hd
  rw [Measure.map_apply hf (differ_measurable hU hV),← hw',
    Measure.map_apply hm (show MeasurableSet {x : γ × γ | x.1 ≠ x.2} from
      differ_measurable measurable_id measurable_id)]
  apply measure_mono_ae
  filter_upwards [hx',hy] with z h1 h2
  change U z.1.2 ≠ V z.2 → z.1.1.1 ≠ z.1.1.2
  exact fun hn he => hn (h1.symm.trans (he.trans h2))

end GraphClustering.Coupling
end
