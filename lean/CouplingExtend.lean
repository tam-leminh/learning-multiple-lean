module

public import CouplingMatch
public import Mathlib.Probability.Kernel.CondDistrib

/-! Conditional sampling lifts a coupling of images to one of the original random elements. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Cycle
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Coupling

variable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
variable {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
variable {U : α → γ} {V : β → γ}


theorem pull (μ : Measure α) [IsProbabilityMeasure μ] (hU : Measurable U)
    (K : Kernel γ β) [IsMarkovKernel K] :
    (μ ⊗ₘ K.comap U hU).map (fun x => (U x.1,x.2)) = μ.map U ⊗ₘ K := by
  have hm : Measurable (fun x : α × β => (U x.1,x.2)) :=
    (hU.comp measurable_fst).prodMk measurable_snd
  ext s hs
  rw [Measure.map_apply hm hs,Measure.compProd_apply (hm hs),Measure.compProd_apply hs,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hU]
  rfl


omit [IsProbabilityMeasure ν] in
theorem readback {ρ : Measure (α × β)} [MeasurableEq γ] (hU : Measurable U) (hV : Measurable V)
    (h1 : ρ.map (fun x => (U x.1,x.2)) = ν.map (fun y => (V y,y))) :
    ρ.snd = ν ∧ ∀ᵐ x ∂ρ, U x.1 = V x.2 := by
  constructor
  · have hl := congrArg Measure.snd h1
    have hj : Measurable (fun x : α × β => (U x.1,x.2)) :=
      (hU.comp measurable_fst).prodMk measurable_snd
    have hk : Measurable (fun y => (V y,y)) := hV.prodMk measurable_id
    unfold Measure.snd at hl
    rw [Measure.map_map measurable_snd hj,Measure.map_map measurable_snd hk] at hl
    change ρ.map Prod.snd = ν.map id at hl
    rw [Measure.map_id] at hl
    exact hl
  have hm : MeasurableSet {x : γ × β | x.1 = V x.2} :=
    measurableSet_eq_fun measurable_fst (hV.comp measurable_snd)
  have hj : Measurable (fun x : α × β => (U x.1,x.2)) := (hU.comp measurable_fst).prodMk measurable_snd
  have hk : Measurable (fun y => (V y,y)) := hV.prodMk measurable_id
  refine (ae_map_iff hj.aemeasurable hm).mp ?_
  rw [h1]
  exact (ae_map_iff hk.aemeasurable hm).mpr (Eventually.of_forall fun _ => rfl)

theorem extend [StandardBorelSpace β] [Nonempty β] [MeasurableEq γ]
    (hU : Measurable U) (hV : Measurable V) (he : μ.map U = ν.map V) :
    ∃ ρ, Joint μ ν ρ ∧ ∀ᵐ x ∂ρ, U x.1 = V x.2 := by
  let K := condDistrib id V ν
  let ρ := μ ⊗ₘ K.comap U hU
  have h1 : ρ.map (fun x => (U x.1,x.2)) = ν.map (fun y => (V y,y)) := by
    rw [pull μ hU K,he]
    exact compProd_map_condDistrib hV.aemeasurable measurable_id.aemeasurable
  have h2 := readback hU hV h1
  exact ⟨ρ,⟨Measure.fst_compProd _ _,h2.1⟩,h2.2⟩

end GraphClustering.Coupling
end
