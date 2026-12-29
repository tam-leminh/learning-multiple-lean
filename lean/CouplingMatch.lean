module

public import CouplingCommon

/-! Match the common mass on the diagonal. Fill the remaining marginals without renormalizing the common part. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Cycle
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Coupling

variable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
variable {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]


theorem match_exists [MeasurableEq α] (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∃ ρ, Joint μ ν ρ ∧ ρ {x | x.1 ≠ x.2} ≤ ENNReal.ofReal (eventTV μ ν) := by
  obtain ⟨κ,hμ,hν,hv⟩ := common μ ν
  let _ : IsFiniteMeasure κ := isFiniteMeasure_of_le _ hμ
  have he : (μ - κ) Set.univ = (ν - κ) Set.univ := by
    rw [Measure.sub_apply MeasurableSet.univ hμ,Measure.sub_apply MeasurableSet.univ hν,
      measure_univ (μ := μ),measure_univ (μ := ν)]
  obtain ⟨B,hB⟩ := fill (μ - κ) (ν - κ) he
  let D := κ.map fun x => (x,x)
  have h1 : D.fst = κ := by
    simpa using Measure.fst_map_prodMk (μ := κ) measurable_id measurable_id
  have h2 : D.snd = κ := by
    simpa using Measure.snd_map_prodMk (μ := κ) measurable_id measurable_id
  have h0 : D {x | x.1 ≠ x.2} = 0 := by
    have hd : MeasurableSet {x : α × α | x.1 ≠ x.2} :=
      (measurableSet_eq_fun measurable_fst measurable_snd).compl
    have hm : Measurable (fun x : α => (x,x)) := measurable_id.prodMk measurable_id
    unfold D
    rw [Measure.map_apply hm hd]
    simp
  refine ⟨B+D,⟨?_,?_⟩,?_⟩
  · rw [Measure.fst_add,hB.left,h1,Measure.sub_add_cancel_of_le hμ]
  · rw [Measure.snd_add,hB.right,h2,Measure.sub_add_cancel_of_le hν]
  rw [add_apply,h0,add_zero]
  refine (measure_mono (Set.subset_univ _)).trans ?_
  rw [← Measure.fst_univ,hB.left,Measure.sub_apply MeasurableSet.univ hμ,measure_univ]
  have hu := ENNReal.ofReal_le_ofReal hv
  rw [measureReal_def,ENNReal.ofReal_sub 1 ENNReal.toReal_nonneg,ENNReal.ofReal_one,
    ENNReal.ofReal_toReal (measure_ne_top _ _)] at hu
  exact hu

end GraphClustering.Coupling
end
