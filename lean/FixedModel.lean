module

public import FixedObserve
public import FixedDiagonal

/-! The HCSBM observation law in the model section of the paper.
The observations consist only of the graph and the feature entries.
Integrating out the posterior draws in the augmented experiment recovers
this law exactly. -/

@[expose] public section
noncomputable section

open MeasureTheory
open GraphClustering.Cycle GraphClustering.Degree GraphClustering.PairTest

namespace GraphClustering.LocalLaw

variable {n p ℓ : ℕ} {δ R τ ν : ℝ} {η : Param ℓ} {b : Fin ℓ → Measure ℝ}

/-- Given the types and signs, use the conditional loading laws, a
standard Gaussian direction and independent standard Gaussian noise. -/
def observedLaw (n p : ℕ) (η : Param ℓ) (τ ν : ℝ) (b : Fin ℓ → Measure ℝ) :
    Measure (Graph n × Entries n p) :=
  ∑ x : Fin n → Label ℓ, ∑ g : Graph n,
    ENNReal.ofReal ((∏ i, labelWeight η (x i)) *
      ∏ e, coin (edgeRate η τ x e) (g e)) •
      (((loadingLaw b x).prod (noise (Fin p))).prod (noise (Fin n × Fin p))).map
        (fun a => (g, fun ij => Real.sqrt (ν / Real.sqrt ((n : ℝ) * p)) *
          ((if (x ij.1).2 then 1 else -1) * Real.sqrt (a.1.1 ij.1)) * a.1.2 ij.2 + a.2 ij))

private theorem prod_finite {A B I : Type} [MeasurableSpace A] [MeasurableSpace B]
    [Fintype I] (μ : I → Measure A) (ρ : Measure B) [SFinite ρ] :
    (∑ i, μ i).prod ρ = ∑ i, (μ i).prod ρ := by
  rw [← Measure.sum_fintype, Measure.prod_sum_left, Measure.sum_fintype]

private theorem prod_push {A B C : Type} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] (μ : Measure A) (ρ : Measure B) [SFinite ρ]
    {f : A → C} (hf : Measurable f) :
    (μ.map f).prod ρ = (μ.prod ρ).map (Prod.map f id) := by
  simpa only [Measure.map_id] using Measure.map_prod_map μ ρ hf measurable_id

private theorem erase_atom (x : Fin n → Label ℓ) (g : Graph n) (h : Fin n → Fin ℓ)
    (ν : ℝ) (b : Fin ℓ → Measure ℝ) :
    ((((loadingLaw b x).map (fun a => ((x,g,h), a))).prod (noise (Fin p))).prod
      (noise (Fin n × Fin p))).map (eraseAux ∘ observeNetwork ν) =
    (((loadingLaw b x).prod (noise (Fin p))).prod (noise (Fin n × Fin p))).map
      (fun a => (g, fun ij => Real.sqrt (ν / Real.sqrt ((n : ℝ) * p)) *
        ((if (x ij.1).2 then 1 else -1) * Real.sqrt (a.1.1 ij.1)) * a.1.2 ij.2 + a.2 ij)) := by
  have : IsProbabilityMeasure (noise (Fin p)) := by unfold noise; infer_instance
  have : IsProbabilityMeasure (noise (Fin n × Fin p)) := by unfold noise; infer_instance
  have hf : Measurable (fun a : Fin n → ℝ => ((x,g,h),a)) := by fun_prop
  rw [prod_push _ _ hf, prod_push _ _ (hf.prodMap measurable_id),
    Measure.map_map (measurable_eraseAux.comp (measurable_observeNetwork ν))
      ((hf.prodMap measurable_id).prodMap measurable_id)]
  congr 1
  funext a
  apply Prod.ext
  · rfl
  · funext ij
    exact observeNetwork_entry ν ((x,g,h), a.1.1) a.1.2 a.2 ij.1 ij.2

private theorem joint_weights_sum [NeZero ℓ] (hδ : 0 < δ) (hη : InBox δ R η)
    (τ : ℝ) (x : Fin n → Label ℓ) (g : Graph n) :
    ∑ h, ENNReal.ofReal (Path.jointMass η τ x g h) =
      ENNReal.ofReal ((∏ i, labelWeight η (x i)) *
        ∏ e, coin (edgeRate η τ x e) (g e)) := by
  have hw (h : Fin n → Fin ℓ) : 0 ≤ ∏ i, posterior η (degree g i) (h i) :=
    Finset.prod_nonneg fun i _ => (posterior_pos hδ hη _ _).le
  simp_rw [Path.jointMass, ENNReal.ofReal_mul' (hw _)]
  rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg (fun h _ => hw h),
    product_total (w := fun i => posterior η (degree g i)) (fun _ => posterior_sum hδ hη _),
    ENNReal.ofReal_one, mul_one]

/-- Removing the auxiliary labels from the network leaves the exact model
law. Posterior normalization is the only property of the auxiliary sampler
needed in this identity. -/
theorem observedLaw_eq [NeZero ℓ] (hδ : 0 < δ) (hη : InBox δ R η) :
    observedLaw n p η τ ν b = (network n p η τ ν b).map eraseAux := by
  have : IsProbabilityMeasure (noise (Fin p)) := by unfold noise; infer_instance
  have : IsProbabilityMeasure (noise (Fin n × Fin p)) := by unfold noise; infer_instance
  have hf := measurable_eraseAux.comp (measurable_observeNetwork (n := n) (p := p) (ℓ := ℓ) ν)
  rw [network, Measure.map_map measurable_eraseAux (measurable_observeNetwork ν),
      ← Measure.mapₗ_apply_of_measurable hf, vertexLaw, observedLaw]
  simp only [prod_finite, Measure.prod_smul_left, map_sum, map_smul]
  simp only [Measure.mapₗ_apply_of_measurable hf, erase_atom]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun g _ => ?_
  rw [← Finset.sum_smul, joint_weights_sum hδ hη]

/-- Normalization for all valid network sizes. -/
theorem observedLaw_valid [NeZero ℓ] [∀ i, IsProbabilityMeasure (b i)]
    (hδ : 0 < δ) (hη : InBox δ R η) (ht : |τ| ≤ 1)
    (hv : ∀ x : Fin n → Label ℓ, ∀ e, edgeRate η τ x e ≤ 1) :
    IsProbabilityMeasure (observedLaw n p η τ ν b) := by
  rw [observedLaw_eq hδ hη]
  exact (Measure.isProbabilityMeasure_map_iff measurable_eraseAux.aemeasurable).mpr
    (network_valid hδ hη ht hv)

theorem observedLaw_prob [NeZero ℓ] [∀ i, IsProbabilityMeasure (b i)]
    (hδ : 0 < δ) (hη : InBox δ R η) (ht : |τ| ≤ 1)
    (hn : 2 * R ^ 2 / δ ≤ n) : IsProbabilityMeasure (observedLaw n p η τ ν b) := by
  rw [observedLaw_eq hδ hη]
  exact (Measure.isProbabilityMeasure_map_iff measurable_eraseAux.aemeasurable).mpr
    (network_prob hδ hη ht hn)

end GraphClustering.LocalLaw
end
