module

public import PairNetwork
public import PairDegree

/-! Proposition 3. The Gaussian shift in the network law is the shift
from the feature model. A graph-only event has exactly its marginal
probability under this same full observation law. -/

@[expose] public section
noncomputable section

open MeasureTheory Filter Topology
open GraphClustering.Cycle GraphClustering.Degree GraphClustering.PairTest

namespace GraphClustering.LocalLaw

variable {n p ℓ : ℕ} {δ R τ τ' ν : ℝ} {η η' : Param ℓ}

private theorem shift_factor {N : ℝ} (hN : 0 ≤ N) (ν : ℝ) :
    Real.sqrt (N * ν) / N = Real.sqrt (ν / N) := by
  rw [Real.sqrt_mul hN, Real.sqrt_div' _ hN, mul_comm, mul_div_assoc, Real.sqrt_div_self,
    div_eq_mul_inv]

/-- The normalized vectors in the trace computation produce the paper's
entrywise signal √(ν/N) zᵢ √bᵢ wⱼ with N = √(np). -/
theorem observeNetwork_entry (ν : ℝ) (v : Vertex n ℓ) (w : Fin p → ℝ)
    (Z : Entries n p) (i : Fin n) (j : Fin p) :
    (observeNetwork ν ((v, w), Z)).2 (i,j) =
      Real.sqrt (ν / Real.sqrt ((n : ℝ) * p)) *
        ((if (v.1.1 i).2 then 1 else -1) * Real.sqrt (v.2 i)) * w j + Z (i,j) := by
  simp only [observeNetwork, shift, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply,
    loadingVector, Path.signal, unitDirection, cycleScale, Fintype.card_fin]
  rw [Real.sqrt_div' (v.2 i) (Nat.cast_nonneg _), ← shift_factor (Real.sqrt_nonneg _) ν,
    Real.sqrt_mul (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  ring

variable [NeZero ℓ] {b : Fin ℓ → Measure ℝ} [∀ i, IsProbabilityMeasure (b i)]

/-- The observation law is normalized whenever all edge rates are valid. -/
theorem network_valid (hδ : 0 < δ) (hη : InBox δ R η) (ht : |τ| ≤ 1)
    (hv : ∀ x : Fin n → Label ℓ, ∀ e, edgeRate η τ x e ≤ 1) :
    IsProbabilityMeasure (network n p η τ ν b) := by
  have : IsProbabilityMeasure (vertexLaw n η τ b) := vertexLaw_valid hδ hη ht hv
  unfold network
  apply (Measure.isProbabilityMeasure_map_iff (measurable_observeNetwork ν).aemeasurable).mpr
  unfold noise
  infer_instance

/-- Uniform sufficient network size for validity of the experiment. -/
theorem network_prob (hδ : 0 < δ) (hη : InBox δ R η) (ht : |τ| ≤ 1)
    (hn : 2 * R ^ 2 / δ ≤ n) : IsProbabilityMeasure (network n p η τ ν b) := by
  apply network_valid hδ hη ht
  exact fun x e => (rate_bounds hδ hη ht x e).2.trans
    (div_le_one_of_le₀ hn (Nat.cast_nonneg _))

/-- Discarding the auxiliary draws and the features recovers the marginal
graph probabilities of the degree fit. -/
theorem network_graph (hδ : 0 < δ) (hη : InBox δ R η) (ht : |τ| ≤ 1)
    (hn : 2 * R ^ 2 / δ ≤ n) (A : Set (Graph n)) :
    (network n p η τ ν b).real {o | o.1.1 ∈ A} =
      graphAvg η τ (Set.indicator A (fun _ => 1)) := by
  have hA : MeasurableSet A := Set.Finite.measurableSet (Set.toFinite A)
  have hm : MeasurableSet {o : Observation n p ℓ | o.1.1 ∈ A} :=
    measurable_fst (measurable_fst hA)
  have : IsProbabilityMeasure (noise (Fin p)) := by unfold noise; infer_instance
  have : IsProbabilityMeasure (noise (Fin n × Fin p)) := by unfold noise; infer_instance
  rw [network, measureReal_def, Measure.map_apply (measurable_observeNetwork ν) hm]
  let G : Set (Vertex n ℓ) := {v | v.1.2.1 ∈ A}
  have he : observeNetwork ν ⁻¹' {o : Observation n p ℓ | o.1.1 ∈ A} =
      (G ×ˢ Set.univ) ×ˢ Set.univ := by
    ext x
    simp [observeNetwork, G]
  rw [he, Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, mul_one, mul_one]
  exact vertexLaw_graph hδ hη ht hn A

/-- Proposition 3, distinct degree parameters. The event is measurable
in the full observation and its membership does not depend on the
posterior draws. Both errors vanish for arbitrary feature dimensions. -/
theorem different_parameters (hδ : 0 < δ) (hη : InBox δ R η) (hη' : InBox δ R η')
    (hne : η ≠ η') (ht : |τ| ≤ 1) (ht' : |τ'| ≤ 1) (p : ℕ → ℕ) (ν ν' : ℝ)
    (b b' : Fin ℓ → Measure ℝ) [∀ i, IsProbabilityMeasure (b i)]
    [∀ i, IsProbabilityMeasure (b' i)] :
    ∃ E : ∀ n, Set (Observation n (p n) ℓ), (∀ n, MeasurableSet (E n)) ∧
      (∀ n g u u' y, ((g,u), y) ∈ E n ↔ ((g,u'), y) ∈ E n) ∧
      Tendsto (fun n => (network n (p n) η τ ν b).real (E n)ᶜ) atTop (𝓝 0) ∧
      Tendsto (fun n => (network n (p n) η' τ' ν' b').real (E n)) atTop (𝓝 0) := by
  obtain ⟨test, _, htest⟩ := pair_degree_test hδ hη hη' hne
  obtain ⟨h₁, h₂⟩ := htest τ τ' ht ht'
  let A (n : ℕ) := {g : Graph n | test n (histogram ℓ g) = true}
  let E (n : ℕ) := {o : Observation n (p n) ℓ | o.1.1 ∈ A n}
  refine ⟨E, fun n => measurable_fst (measurable_fst (Set.toFinite (A n)).measurableSet),
    fun _ _ _ _ _ => Iff.rfl, ?_, ?_⟩
  · refine h₁.congr' ?_
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop (2 * R ^ 2 / δ))] with n hn
    change _ = (network n (p n) η τ ν b).real {o | o.1.1 ∈ (A n)ᶜ}
    rw [network_graph hδ hη ht hn]
    apply congrArg (graphAvg η τ)
    funext g
    cases h : test n (histogram ℓ g) <;> simp [A, Set.indicator, h]
  · refine h₂.congr' ?_
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop (2 * R ^ 2 / δ))] with n hn
    change _ = (network n (p n) η' τ' ν' b').real {o | o.1.1 ∈ A n}
    rw [network_graph hδ hη' ht' hn]
    apply congrArg (graphAvg η' τ')
    funext g
    cases h : test n (histogram ℓ g) <;> simp [A, Set.indicator, h]

end GraphClustering.LocalLaw
end
