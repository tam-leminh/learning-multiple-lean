module

public import CouplingGaussian

/-! Preserve both unsmoothed marginals in the construction using independent Gaussian perturbations. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Cycle
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Coupling

variable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
variable {I : Type} [Fintype I] {η u : ℝ}
variable {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
variable {F F₀ : α → I → ℝ} {G : β → I → ℝ}


abbrev Pair (α I : Type*) := α × (I → ℝ)

def perturb (F : α → I → ℝ) (η : ℝ) (x : Pair α I) : I → ℝ := F x.1 + η • x.2

omit [Fintype I] in
theorem measurable_perturb (h : Measurable F) (η : ℝ) : Measurable (perturb F η) :=
  (h.comp measurable_fst).add (measurable_snd.const_smul η)

omit [IsProbabilityMeasure μ] in
theorem perturb_map (μ : Measure α) (h : Measurable F) (η : ℝ) :
    (μ.prod (smoothNoise I)).map (perturb F η) = smoothLaw (μ.map F) η := by
  have he : (μ.map F).prod (smoothNoise I) =
      (μ.prod (smoothNoise I)).map (Prod.map F id) := by
    simpa only [Measure.map_id] using Measure.map_prod_map μ (smoothNoise I) h measurable_id
  unfold smoothLaw
  rw [he,Measure.map_map (by fun_prop) (h.prodMap measurable_id)]
  rfl

structure Smooth (μ : Measure α) (ν : Measure β) (F : α → I → ℝ) (G : β → I → ℝ)
    (η : ℝ) (ρ : Measure (Pair α I × Pair β I)) : Prop where
  joint : Joint (μ.prod (smoothNoise I)) (ν.prod (smoothNoise I)) ρ
  mismatch : ρ.real (differ (perturb F η) (perturb G η)) ≤
    eventTV (smoothLaw (μ.map F) η) (smoothLaw (ν.map G) η)

theorem smooth_exists [StandardBorelSpace α] [Nonempty α] [StandardBorelSpace β] [Nonempty β]
    (μ : Measure α) [IsProbabilityMeasure μ] (ν : Measure β) [IsProbabilityMeasure ν]
    (hF : Measurable F) (hG : Measurable G) (η : ℝ) :
    ∃ ρ, Smooth μ ν F G η ρ := by
  obtain ⟨ρ,h1,h2⟩ := image_joint (μ.prod (smoothNoise I)) (ν.prod (smoothNoise I))
    (measurable_perturb hF η) (measurable_perturb hG η)
  have hz := tv_bound ((μ.prod (smoothNoise I)).map (perturb F η))
    ((ν.prod (smoothNoise I)).map (perturb G η)) MeasurableSet.empty
  simp only [measureReal_empty,sub_zero] at hz
  rw [perturb_map μ hF,perturb_map ν hG] at h2 hz
  exact ⟨ρ,h1,ENNReal.toReal_le_of_le_ofReal hz h2⟩

variable {ρ : Measure (Pair α I × Pair β I)}

def project (x : Pair α I × Pair β I) := (x.1.1,x.2.1)

omit [Fintype I] in
theorem proj_meas : Measurable (project (α := α) (β := β) (I := I)) :=
  (measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem Smooth.first (h : Smooth μ ν F G η ρ) :
    HasLaw (fun z => z.1.1) μ ρ :=
  (show HasLaw Prod.fst μ (μ.prod (smoothNoise I)) from
    ⟨measurable_fst.aemeasurable,Measure.fst_prod⟩).comp
    (show HasLaw Prod.fst _ ρ from ⟨measurable_fst.aemeasurable,h.joint.left⟩)

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem Smooth.second (h : Smooth μ ν F G η ρ) :
    HasLaw (fun z => z.2.1) ν ρ :=
  (show HasLaw Prod.fst ν (ν.prod (smoothNoise I)) from
    ⟨measurable_fst.aemeasurable,Measure.fst_prod⟩).comp
    (show HasLaw Prod.snd _ ρ from ⟨measurable_snd.aemeasurable,h.joint.right⟩)

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem Smooth.unperturbed (h : Smooth μ ν F G η ρ) :
    Joint μ ν (ρ.map project) := by
  have h1 : Measurable (fun z : Pair α I × Pair β I => z.1.1) := measurable_fst.comp measurable_fst
  have h2 : Measurable (fun z : Pair α I × Pair β I => z.2.1) := measurable_fst.comp measurable_snd
  exact ⟨(Measure.fst_map_prodMk h1 h2).trans h.first.map_eq,
    (Measure.snd_map_prodMk h1 h2).trans h.second.map_eq⟩

omit [IsProbabilityMeasure ν] in
theorem Smooth.left_noise (h : Smooth μ ν F G η ρ) :
    HasLaw (fun z => z.1.2) (smoothNoise I) ρ :=
  (show HasLaw Prod.snd _ (μ.prod (smoothNoise I)) from
    ⟨measurable_snd.aemeasurable,Measure.snd_prod⟩).comp
    (show HasLaw Prod.fst _ ρ from ⟨measurable_fst.aemeasurable,h.joint.left⟩)

omit [IsProbabilityMeasure μ] in
theorem Smooth.right_noise (h : Smooth μ ν F G η ρ) :
    HasLaw (fun z => z.2.2) (smoothNoise I) ρ :=
  (show HasLaw Prod.snd _ (ν.prod (smoothNoise I)) from
    ⟨measurable_snd.aemeasurable,Measure.snd_prod⟩).comp
    (show HasLaw Prod.snd _ ρ from ⟨measurable_snd.aemeasurable,h.joint.right⟩)

end GraphClustering.Coupling
end
