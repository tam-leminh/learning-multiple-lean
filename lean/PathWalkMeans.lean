module

public import PathWalkMeansPoly
public import PathWalkIntegrated
public import PathWalkDeltaResult

/-! Uniform bounds for orders one, two and four. A single bound on the
sum of absolute polynomial means controls all trial tuples, with an
extra factor 1/n for the unmatched terms in the two-segment trace. -/

@[expose] public section
noncomputable section
namespace GraphClustering.Path.Walk
open MeasureTheory Degree GraphClustering.Path.Basis

variable {ℓ n L j : ℕ} {η : Param ℓ} {δ R τ B G D : ℝ} {Q : Fin ℓ → Measure ℝ}
  [NeZero ℓ] [∀ i, IsProbabilityMeasure (Q i)]

/-- Integrability of the observed statistic, before taking means. This
uses only the loading support and bounded trial functions, for any order. -/
theorem statistic_integrable (hδ : 0 < δ) (hη : InBox δ R η) (ht : |τ| ≤ 1)
    (hn : 2*R^2/δ ≤ n) (hQ : ∀ i, ∀ᵐ x ∂Q i, x ∈ Set.Icc (0:ℝ) 2)
    (opened : Bool) (L : ℕ) (e : Fin (j+1) → Candidate) {t₀ : ℝ}
    (he : ∀ k, Bounded t₀ G (e k)) :
    Integrable (statistic opened η L e) (comparison n η τ Q) := by
  have hp := sampler_preserving (ν := Q) hδ hη ht hn
  apply (hp.integrable_comp (statistic_measurable opened η L e).aestronglyMeasurable).mp
  have hi : Integrated η τ Q n := integrated hδ hη ht hn hQ
  have hw := Wraw_controlled (n := n) (ℓ := ℓ) (L := L) opened e he
  refine ((hi (t := fun k => (e k).t) hw).1.div_const (n:ℝ)).congr ?_
  filter_upwards [drawGraph_upper (ν := Q) hδ hη ht hn] with d hd
  rw [Function.comp_apply, Walk.statistic_expansion opened η L e d hd]
  simp [poly, values, indicator, extra]

theorem means_at (hδ : 0 < δ) (hη : InBox δ R η) (ht : |τ| ≤ 1)
    (hn : 2*R^2/δ ≤ n) (_hQ : ∀ i, ∀ᵐ x ∂Q i, x ∈ Set.Icc (0:ℝ) 2)
    (hi : Integrated η τ Q n)
    (hb : ∀ k ∈ ({1,2,4} : Finset ℕ),
      Budget η τ B Q n L k (2 * (max 1 (max G (G^2)))^k) D) :
    MeansAt η τ B G Q n L D := by
  constructor
  · intro opened j hj e he
    exact statistic_mean_bound hδ hη ht hn hi (hb _ hj) opened e (fun i => (he i).t)
      (Wraw_controlled opened e he)
  · exact open_mean_exact hδ hη ht hn Q L
  · intro e f he hf
    have h : ∀ k, Bounded (Pattern.interactionCap η B) G (![e,f] k) := by
      intro k
      fin_cases k
      · exact he
      · exact hf
    exact trace_mean_residual hδ hη ht hn hi (hb 2 (by decide)) e f (fun i => (h i).t)
      ((Wraw_controlled false ![e,f] h).traceResidual (by positivity))

theorem means_of_budget (hδ : 0 < δ) (hη : InBox δ R η) (ht : |τ| ≤ 1)
    (hn : 2*R^2/δ ≤ n) (hQ : ∀ i, ∀ᵐ x ∂Q i, x ∈ Set.Icc (0:ℝ) 2)
    (hb : ∀ k ∈ ({1,2,4} : Finset ℕ),
      Budget η τ B Q n L k (2 * (max 1 (max G (G^2)))^k) D) :
    MeansAt η τ B G Q n L D :=
  means_at hδ hη ht hn hQ (integrated hδ hη ht hn hQ) hb

end GraphClustering.Path.Walk
end
