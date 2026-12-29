module

public import PathRawProgram
public import PathRawRound
public import PathRawRefresh

/-! Transfer the simultaneous estimates to the observed graph with fair-bit posterior sampling. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.PairTest GraphClustering.Replicate GraphClustering.GraphSample GraphClustering.Cycle.Compute
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Path.Raw

variable {n ℓ j : ℕ} [NeZero ℓ]

private theorem round_product {α β γ ζ : Type}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace ζ]
    {μ : Measure α} {ν : Measure β} {ξ : Measure γ} [IsProbabilityMeasure μ]
    {f : α → β} {g : α → γ} {b : γ → β}
    (hf : MeasurePreserving f μ ν) (hg : MeasurePreserving g μ ξ) (hb : Measurable b)
    (κ : Measure ζ) [IsProbabilityMeasure κ] {E : Set (β × ζ)} (hE : MeasurableSet E) :
    (ν.prod κ).real E ≤ (ξ.prod κ).real (Prod.map b id ⁻¹' E) +
      μ.real {x | b (g x) ≠ f x} := by
  let B := {x | b (g x) ≠ f x}
  let A := Prod.map g (@id ζ) ⁻¹' (Prod.map b id ⁻¹' E)
  have hsub : Prod.map f (@id ζ) ⁻¹' E ⊆ A ∪ (B ×ˢ Set.univ) := by
    intro x hx
    by_cases he : b (g x.1) = f x.1
    · left
      change (b (g x.1),x.2) ∈ E
      rw [he]
      exact hx
    exact Or.inr ⟨he,Set.mem_univ _⟩
  have hm := hE.preimage (hb.prodMap (measurable_id (α := ζ)))
  rw [← (hf.prod (MeasurePreserving.id κ)).measureReal_preimage hE.nullMeasurableSet,
    ← (hg.prod (MeasurePreserving.id κ)).measureReal_preimage hm.nullMeasurableSet]
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans_eq ?_)
  rw [measureReal_prod_prod,probReal_univ,mul_one]

/-- The event uses only the primitive network variables and independent
finite words for the posterior draws and the coloring algorithm. -/
def Success (j k : ℕ) (P : Population ℓ) (f : Histogram ℓ → Param ℓ) (n : ℕ)
    (B₁ B₂ G d D c M F : ℝ) : Prop :=
  let θ := fun g : Graph n => f (histogram ℓ g)
  IsProbabilityMeasure (rawLaw P n) ∧
  ∃ E : Set ((Point n ℓ × Words n j) × GraphRandom.Code n B₂ k),
    MeasurableSet E ∧
    1 - F * (n:ℝ)^(-M) ≤ (((rawLaw P n).prod (wordLaw n j)).prod
      (GraphRandom.one n B₂ k)).real E ∧
    ∀ w ∈ E, Approx.Bounds P θ B₁ B₂ G d D c (generate θ w.1) w.2

/-- The matrix in the cost bound is literally the one in the statistical
event. The graph and random words suffice to evaluate it. -/
theorem same_data (f : Histogram ℓ → Param ℓ) (w : Point n ℓ × Words n j) :
    let θ := fun g : Graph n => f (histogram ℓ g)
    let v := generate θ w
    fromGraph (θ v.1.2.1) v.1.2.1 v.1.2.2 = data f w.1.2.1 w.2 := rfl

theorem success_of_guarantee {k : ℕ} {δ R B₁ B₂ G d D c M F : ℝ}
    {P : Population ℓ} {f : Histogram ℓ → Param ℓ} (hδ : 0 < δ)
    (hη : InBox δ R P.η) (hθ : ∀ g : Graph n, InBox δ R (f (histogram ℓ g)))
    (hn : 4*R^2/δ ≤ n) (hn' : 0 < n) (hj : M+1 ≤ (j:ℝ))
    (h : Approx.Guarantee k P (fun g : Graph n => f (histogram ℓ g)) B₁ B₂ G d D c M F) :
    Success j k P f n B₁ B₂ G d D c M (F + ℓ) := by
  let θ := fun g : Graph n => f (histogram ℓ g)
  obtain ⟨_,E,hE,hprob,hgood⟩ := h
  have hp := Raw.raw_prob (P := P) (n := n) hδ hη hn
  have ha := augment_preserving (P := P) (θ := θ) hδ hη hθ hn
  have he := (MeasurePreserving.id (rawLaw P n)).prod (encode_preserving n j)
  have hm := measurable_generate (j := j) θ
  have hh := round_product ha he hm (GraphRandom.one n B₂ k) hE
  let A := Prod.map (generate (j := j) θ) (@id (GraphRandom.Code n B₂ k)) ⁻¹' E
  have herr := round_error (θ := θ) hδ hn' hj (rawLaw P n) hθ
  have hu : 1 - F * (n:ℝ)^(-M) ≤
      (((rawLaw P n).prod (wordLaw n j)).prod (GraphRandom.one n B₂ k)).real A +
        ℓ * (n:ℝ)^(-M) := (hprob.trans hh).trans (add_le_add_right herr _)
  refine ⟨hp,A,hE.preimage (hm.prodMap measurable_id),?_, fun w hw => hgood (generate θ w.1,w.2) hw⟩
  rw [add_mul,← sub_sub]
  exact sub_le_iff_le_add.mpr hu

end GraphClustering.Path.Raw
end
