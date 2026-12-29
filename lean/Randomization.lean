module

public import Mathlib.Probability.Kernel.Composition.WithDensity
public import Restricted

/-!
Appendix D, Lean Lemma 8. The random seed can depend on the observations through
any common Markov kernel. The density of the retained observations extends
to the enlarged observation space by ignoring the seed.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace GraphClustering

variable {S Ω R : Type*} [MeasurableSpace S] [MeasurableSpace Ω] [MeasurableSpace R]
  {Q : Measure Ω} [IsFiniteMeasure Q] {L : Ω → ℝ≥0∞}
  (K : Kernel Ω R) [IsMarkovKernel K]

/-- Use the same seed kernel under the restricted law and the reference law. -/
theorem randomization_density {μ : Measure Ω} (hL : Measurable L)
    (hμ : μ = Q.withDensity L) :
    μ ⊗ₘ K = (Q ⊗ₘ K).withDensity (L ∘ Prod.fst) := by
  rw [hμ]
  exact Measure.withDensity_compProd hL

/-- Draw the seed using only the observation, retain the original latent event
and report both the observation and the seed. The restricted measure is never
renormalized. -/
theorem restricted_randomization_density {P : Measure S} [IsFiniteMeasure P]
    {obs : S → Ω} (hobs : Measurable obs) {D : Set S} (hD : MeasurableSet D)
    (hL : Measurable L) (hden : (P.restrict D).map obs = Q.withDensity L) :
    ((P ⊗ₘ K.comap obs hobs).restrict (Prod.fst ⁻¹' D)).map (Prod.map obs id) =
      (Q ⊗ₘ K).withDensity (L ∘ Prod.fst) := by
  rw [← randomization_density K hL hden]
  have hm : Measurable (Prod.map obs (id : R → R)) := hobs.prodMap measurable_id
  ext A hA
  rw [Measure.map_apply hm hA, Measure.restrict_apply (hm hA),
      Measure.compProd_apply ((hm hA).inter (measurable_fst hD)), Measure.compProd_apply hA,
      lintegral_map (Kernel.measurable_kernel_prodMk_left hA) hobs, ← lintegral_indicator hD]
  apply lintegral_congr
  intro s
  rw [Kernel.comap_apply]
  by_cases hs : s ∈ D
  · rw [indicator_of_mem hs]
    congr 1
    ext r
    simp [hs]
  · rw [indicator_of_notMem hs]
    have hempty : Prod.mk s ⁻¹' ((Prod.map obs (id : R → R)) ⁻¹' A ∩ Prod.fst ⁻¹' D) = ∅ := by
      ext r
      simp [hs]
    rw [hempty, measure_empty]

/-- Apply (13) to an estimator and an event that use the random seed.
The density assumption concerns the unseeded observation alone. -/
theorem randomized_interval_bound {ι Θ : Type*} [MeasurableSpace Θ]
    {π : Measure Θ} {Q₀ : Measure Ω} [IsProbabilityMeasure π] [IsProbabilityMeasure Q₀]
    {ε : ℝ} (B : IntervalPartition ι ε) (he : 0 < ε)
    (P : Θ → Measure S) [∀ θ, IsProbabilityMeasure (P θ)]
    {D : Θ → Set S} (hD : ∀ θ, MeasurableSet (D θ))
    {obs : Θ → S → Ω} (hobs : ∀ θ, Measurable (obs θ))
    {L₀ : Θ × Ω → ℝ≥0∞} (hL : Measurable L₀)
    (hden : ∀ θ, ((P θ).restrict (D θ)).map (obs θ) = Q₀.withDensity (fun o => L₀ (θ,o)))
    {c : Θ → ℝ} (hc : Measurable c) {u : Ω × R → ℝ} (hu : Measurable u)
    {A : Set (Ω × R)} (hA : MeasurableSet A) :
    (∫⁻ θ, (P θ ⊗ₘ K.comap (obs θ) (hobs θ))
      (((Prod.map (obs θ) id) ⁻¹' {o | o ∈ A ∧ |u o - c θ| ≤ ε}) ∩ (Prod.fst ⁻¹' D θ)) ∂π)
    ≤ (4 * (Q₀ ⊗ₘ K) A * ∑' i, ∫⁻ o,
       B.likelihood π c (fun p : Θ × (Ω × R) => L₀ (p.1,p.2.1)) i o ^ 2 ∂(Q₀ ⊗ₘ K))
       ^ (1 / (2 : ℝ)) := by
  exact restricted_interval_bound B he
    (fun θ => P θ ⊗ₘ K.comap (obs θ) (hobs θ)) (fun θ => Prod.fst ⁻¹' D θ)
    (fun θ => (hobs θ).prodMap measurable_id)
    (hL.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
    (fun θ => restricted_randomization_density K (hobs θ) (hD θ)
      (hL.comp (measurable_const.prodMk measurable_id)) (hden θ)) hc hu hA

end GraphClustering
