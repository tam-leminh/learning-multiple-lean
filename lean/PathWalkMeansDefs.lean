module

public import PathWalkBudget
public import PathWalkLoadingDefs

/-! The comparison-law means of untruncated walks. The bounds hold
uniformly over the trial functions and account separately for the
matched and unmatched terms of the two-segment trace. -/

@[expose] public section
noncomputable section
namespace GraphClustering.Path.Walk
open MeasureTheory Degree GraphClustering.Path.Basis PairTest

variable {ℓ n L j : ℕ} {η : Param ℓ} {δ R τ : ℝ} {Q : Fin ℓ → Measure ℝ}

structure MeansAt (η : Param ℓ) (τ B G : ℝ) (Q : Fin ℓ → Measure ℝ)
    (n L : ℕ) (D : ℝ) : Prop where
  bound : ∀ (opened : Bool) {j : ℕ}, j+1 ∈ ({1,2,4} : Finset ℕ) →
    ∀ e : Fin (j+1) → Candidate, (∀ k, Bounded (Pattern.interactionCap η B) G (e k)) →
      |∫ v, statistic opened η L e v ∂comparison n η τ Q| ≤ D
  open_eq : ∀ e : Candidate,
    (∫ v, statistic true η L (fun _ : Fin 1 => e) v ∂comparison n η τ Q) =
      ∫ v, leadingOpen η e L v ∂comparison n η τ Q
  trace_le : ∀ e f : Candidate, Bounded (Pattern.interactionCap η B) G e →
    Bounded (Pattern.interactionCap η B) G f →
    |(∫ v, statistic false η L ![e,f] v ∂comparison n η τ Q) -
      ∫ v, leadingTrace η e f L v ∂comparison n η τ Q| ≤ D / n

theorem statistic_measurable (opened : Bool) (η : Param ℓ) (L : ℕ)
    (e : Fin j → Candidate) :
    Measurable (statistic (n := n) opened η L e) := by
  apply measurable_from_prod_countable_right
  rintro ⟨x,g,h⟩
  let M := chain (fun i => Path.raw (fromGraph η g h) L (e i))
  cases opened with
  | false => exact measurable_const (a := M.trace / n)
  | true =>
    change Measurable (fun b => form M (vertexSignal x b))
    have hx := continuous_vertexSignal x
    exact (hx.dotProduct (continuous_const.matrix_mulVec hx)).measurable

theorem comparison_sampler_integral [NeZero ℓ] [∀ i, IsProbabilityMeasure (Q i)]
    (hδ : 0 < δ) (hη : InBox δ R η) (ht : |τ| ≤ 1) (hn : 2*R^2/δ ≤ n)
    {F : Vertex n ℓ → ℝ} (hm : Measurable F) :
    (∫ v, F v ∂comparison n η τ Q) =
      ∫ d, F (sampler d) ∂Measure.pi (drawLaw η τ Q) := by
  have hp := sampler_preserving (ν := Q) hδ hη ht hn
  rw [← hp.map_eq, integral_map hp.measurable.aemeasurable hm.aestronglyMeasurable]

end GraphClustering.Path.Walk
end
