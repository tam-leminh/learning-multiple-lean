module

public import Proposition3
public import PropOnePosterior
public import GraphSampling
public import Mathlib.MeasureTheory.Integral.Average

/-! Derandomization for two network laws with a common propensity distribution. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Filter MeasureTheory GraphClustering.Degree GraphClustering.Recovery
open GraphClustering.PairTest GraphClustering.Cycle
open scoped ENNReal Classical
namespace GraphClustering.LocalLaw

variable {ℓ n p : ℕ}

private def useTable (t : Table n ℓ) (x : Graph n × Entries n p) : Observation n p ℓ :=
  ((x.1,t x.1),x.2)

private theorem useTable_meas (t : Table n ℓ) :
    Measurable (useTable (p := p) t) :=
  (measurable_fst.prodMk ((measurable_of_countable t).comp measurable_fst)).prodMk
    measurable_snd

private theorem refresh_product {X Y Z I : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] [MeasurableSpace I] {μ : Measure X} {σ : Measure I}
    (ν : Measure Y) (ρ : Measure Z) [SFinite μ] [SFinite ν] [SFinite ρ] [SFinite σ]
    {G : X × I → X} (hG : MeasurePreserving G (μ.prod σ) μ) :
    MeasurePreserving (fun z : ((X × Y) × Z) × I =>
      ((G (z.1.1.1,z.2),z.1.1.2),z.1.2))
      (((μ.prod ν).prod ρ).prod σ) ((μ.prod ν).prod ρ) := by
  have h₁ := GraphSample.shuffle_preserving (μ.prod ν) ρ σ
  have h₂ := (GraphSample.shuffle_preserving μ ν σ).prod (MeasurePreserving.id ρ)
  exact (((hG.prod (MeasurePreserving.id ν)).prod (MeasurePreserving.id ρ)).comp (h₂.comp h₁))

variable [NeZero ℓ]

private theorem table_average (P : Population ℓ) :
    ∀ᶠ n in atTop, ∀ (p : ℕ) (S : Set (Observation n p ℓ)), MeasurableSet S →
      (∫⁻ t, P.observed n p (useTable t ⁻¹' S) ∂tableLaw P n) =
        network n p P.η P.τ P.ν P.b S := by
  obtain ⟨δ,R,hδ,hη,_⟩ := P.common_box P
  filter_upwards [replace_preserving P,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (2*R^2/δ))] with n hr hn
  intro p S hs
  have hv : IsProbabilityMeasure (vertexLaw n P.η P.τ P.b) :=
    vertexLaw_prob hδ hη P.interaction.le hn
  have : IsProbabilityMeasure (noise (Fin p)) := by unfold noise; infer_instance
  have : IsProbabilityMeasure (noise (Fin n × Fin p)) := by unfold noise; infer_instance
  change MeasurePreserving replaceAux
    ((vertexLaw n P.η P.τ P.b).prod (tableLaw P n)) (vertexLaw n P.η P.τ P.b) at hr
  have hp := refresh_product (noise (Fin p)) (noise (Fin n × Fin p)) hr
  have hm := hs.preimage (measurable_observeNetwork P.ν)
  rw [network,Measure.map_apply (measurable_observeNetwork P.ν) hs,
    ← hp.measure_preimage hm.nullMeasurableSet,Measure.prod_apply_symm (hm.preimage hp.measurable)]
  refine lintegral_congr fun t => ?_
  have ht := hs.preimage (useTable_meas t)
  rw [Population.observed,observedLaw_eq hδ hη,Measure.map_apply measurable_eraseAux ht,
    network,Measure.map_apply (measurable_observeNetwork _) (ht.preimage measurable_eraseAux)]
  rfl

omit [NeZero ℓ] in
private theorem table_common (P Q : Population ℓ) (heq : P.η = Q.η) :
    tableLaw P n = tableLaw Q n := by
  have ht (g : Graph n) : tableWeight P g = tableWeight Q g := by
    funext u
    rw [tableWeight,tableWeight,heq]
  simp only [tableLaw,ht]

/-- Membership in the selected event chooses P. Both errors are evaluated
on the observed graph and feature entries, without the posterior draws. -/
theorem select_observed (P Q : Population ℓ) (heq : P.η = Q.η) :
    ∀ᶠ n : ℕ in atTop, ∀ (p : ℕ) (E : Set (PairTest.Observation n p ℓ)),
      MeasurableSet E → ∃ E' : Set (Graph n × PairTest.Entries n p), MeasurableSet E' ∧
      (P.observed n p).real E'ᶜ + (Q.observed n p).real E' ≤
        (PairTest.network n p P.η P.τ P.ν P.b).real Eᶜ +
        (PairTest.network n p Q.η Q.τ Q.ν Q.b).real E := by
  obtain ⟨δ,R,hδ,hP,hQ⟩ := P.common_box Q
  filter_upwards [table_average P,table_average Q,P.observed_prob,Q.observed_prob,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2*R^2/δ))]
      with n h₁ h₂ h₃ h₄ hn
  intro p E hE
  have := h₃ p
  have := h₄ p
  have : IsProbabilityMeasure (network n p P.η P.τ P.ν P.b) :=
    network_prob hδ hP P.interaction.le hn
  have : IsProbabilityMeasure (network n p Q.η Q.τ Q.ν Q.b) :=
    network_prob hδ hQ Q.interaction.le hn
  let F (t : Table n ℓ) := P.observed n p (useTable t ⁻¹' Eᶜ)
  let G (t : Table n ℓ) := Q.observed n p (useTable t ⁻¹' E)
  have hf := h₁ p Eᶜ hE.compl
  have hg := h₂ p E hE
  rw [← table_common P Q heq] at hg
  obtain ⟨t,ht⟩ := exists_le_lintegral (μ := tableLaw P n)
    (measurable_of_countable (fun t => F t + G t)).aemeasurable
  rw [lintegral_add_left (measurable_of_countable F)] at ht
  unfold F G at ht
  rw [hf,hg,Set.preimage_compl] at ht
  refine ⟨useTable t ⁻¹' E,hE.preimage (useTable_meas t),?_⟩
  unfold Measure.real
  rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
    ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨measure_ne_top _ _,measure_ne_top _ _⟩) ht

end GraphClustering.LocalLaw
end
