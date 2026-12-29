module

public import PathApproxAll

/-! A simultaneous estimate on a measurable event in the product experiment. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real Matrix
open GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.PairTest
open GraphClustering.Path GraphClustering.Path.Basis GraphClustering.Replicate
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Path.Approx

variable {ℓ n : ℕ}

/-- The fitted or true experiment and independent fair bits. -/
def Guarantee (k : ℕ) (P : Population ℓ) (θ : Graph n → Param ℓ)
    (B₁ B₂ G d D c M F : ℝ) : Prop :=
  IsProbabilityMeasure (walkLaw P θ) ∧
  ∃ E : Set (Vertex n ℓ × GraphRandom.Code n B₂ k), MeasurableSet E ∧
    1 - F * (n : ℝ)^(-M) ≤ ((walkLaw P θ).prod (GraphRandom.one n B₂ k)).real E ∧
    ∀ w ∈ E, Bounds P θ B₁ B₂ G d D c w.1 w.2

private theorem intersect_bound {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {U : Set (α × β)} {S : Set α} (hS : MeasurableSet S) (a b r : ℝ)
    (h₁ : 1 - a * r ≤ μ.real S) (h₂ : 1 - b * r ≤ (μ.prod ν).real U) :
    1 - (a + b) * r ≤ (μ.prod ν).real (U ∩ Prod.fst ⁻¹' S) := by
  have h := measureReal_union_add_inter (μ := μ.prod ν) (s := U)
    (hS.preimage measurable_fst)
  rw [measurePreserving_fst.measureReal_preimage hS.nullMeasurableSet] at h
  have hu : (μ.prod ν).real (U ∪ Prod.fst ⁻¹' S) ≤ 1 := measureReal_le_one
  linarith only [h₁,h₂,h,hu]

/-- The cost exponent and the number of color tables are uniform over
the population. Any measurable event for the exact walk estimates together
with fit accuracy transfers to the independent-bit experiment. -/
theorem transfer [NeZero ℓ] {δ R B₀ B₁ B₂ G d : ℝ} (hδ : 0 < δ) (hR : δ ≤ R)
    (h₀ : 0 ≤ B₀) (h₁ : B₀ < B₁) (h₂ : B₁ < B₂) (hB : B₂ < 1) (hG : 0 < G) (hd : 0 < d)
    (Λ M C D c F : ℝ) :
    ∃ k p : ℕ, ∀ᶠ n : ℕ in atTop, Color.BitProgram n (walkCutoff n B₂) k p ∧
    ∀ (P : Population ℓ) (θ : Graph n → Param ℓ) (S : Set (Vertex n ℓ)),
      InBox δ R P.η → P.B ≤ B₀ → P.ν^2 * P.Phi ≤ Λ → (∀ g, InBox δ R (θ g)) →
      IsProbabilityMeasure (walkLaw P θ) → MeasurableSet S →
      1 - F * (n:ℝ)^(-M) ≤ (walkLaw P θ).real S →
      S ⊆ walkJointSuccess P θ B₁ B₂ G d D c C →
      Guarantee k P θ B₁ B₂ G d D c M (F + 2) := by
  obtain ⟨K,hK,hprof⟩ := profiles_bounded (ℓ := ℓ) hδ hR h₀ h₁ h₂ hB hG C Λ
  obtain ⟨k,p,hbit⟩ := Color.color_law hδ (h₀.trans_lt (h₁.trans h₂)) hB R M
  refine ⟨k,p,?_⟩
  filter_upwards [hprof,hbit,bounds_eventually (ℓ := ℓ) hd hG hK B₁ B₂ D c]
    with n hp hb hu
  refine ⟨hb.1,?_⟩
  intro P θ S hP hP' hΛ hθ hμ hS hprob hsub
  obtain ⟨U,hU,h₂',ha⟩ := hb.2 ℓ P θ hP hθ
  refine ⟨hμ, U ∩ Prod.fst ⁻¹' S, hU.inter (hS.preimage measurable_fst),
    intersect_bound _ _ hS F 2 _ hprob h₂', ?_⟩
  intro w hw
  obtain ⟨hacc,hz⟩ := ha w hw.1
  obtain ⟨hv,hdist⟩ := hsub hw.2
  obtain ⟨hν,hbnd⟩ := hp P hP hP' hΛ _ (hθ _) hdist
  exact hu hv hacc hz hν (hbnd d)

end GraphClustering.Path.Approx
end
