module

public import ShortSearchRule

/-! Lemma 12(i). A single randomized rule and profile for every admissible aspect ratio. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory
open scoped Classical Topology ENNReal NNReal RealInnerProductSpace ProbabilityTheory
namespace GraphClustering

open Inference CandidateNet ShortSearch

variable {ℓ m : ℕ} [NeZero ℓ] [NeZero m]

theorem lemma12_first (F : Classes ℓ) (g : Cube.Given) (hm : m = 2 * Cube.dimension ℓ g) :
    ∃ f : GraphSample.Rule m, ∃ u : ShortSearch.Report f,
      (∀ a n p, @Measurable _ _ _ (borel Path.Space) (u a n p)) ∧
      (∀ a n p w, |(f a n p).output w| ≤ 1) ∧
      ∀ b : ℝ, 1 ≤ b → ShortSearch.Rate F g f u b := by
  obtain ⟨B₁,h₁,h₁'⟩ := exists_between F.limit_lt
  obtain ⟨B₂,h₂,h₂'⟩ := exists_between h₁'
  obtain ⟨S⟩ := CandidateNet.setup F h₁ h₁'
  exact ⟨ShortSearch.rule S B₂ g, ShortSearch.selected S B₂ g, measurable_selected S B₂ g,
    output_le S B₂ g, fun _ hb => rule_bound S h₂ h₂' hm hb⟩

end GraphClustering
end
