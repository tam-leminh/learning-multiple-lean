module

public import NetProgram

/-! Candidate profiles in Appendix O. The search horizon uses the sample size alone. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.Cube GraphClustering.Replicate GraphClustering.Cycle GraphClustering.Inference GraphClustering.CandidateNet
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering


/-- Lemma 21. Fix one construction for the class and the enlarged
subcritical interval. Its size bound holds for every graph. The program
works uniformly in the observed degrees and supplied parameters. A single
event controls the lists across all scales and choices of side information. -/
theorem lemma21 {ℓ : ℕ} [NeZero ℓ] (F : Classes ℓ) {B : ℝ}
    (hB : F.limit < B) (hB' : B < 1) :
    ∃ (S : Setup F B) (K C : ℝ), 1 ≤ K ∧ 1 ≤ C ∧
      (∀ (n : ℕ) (x : Graph n) (g : Given) (p : Info) (j : ℕ), j ≤ searchHorizon n →
        ((S.net n (CandidateNet.fit F x) g p j).card:ℝ) ≤ K * (1/spacing j)^(dimension ℓ g)) ∧
      (∀ᶠ n in atTop, S.computable n) ∧
      ∀ (levels : ℕ → ℝ) (A : ℝ), 0 < A → Window levels A →
      ∀ᶠ n in atTop,
        (∀ (x : Graph n) (g : Given) (p : Info), Packed S n (CandidateNet.fit F x) g p) ∧
        ∀ P ∈ F.atLevel (levels n), ∃ E : Set (Graph n), MeasurableSet E ∧
          graphAvg P.η P.τ (Set.indicator E (fun _ => 1)) ≤ C/(n:ℝ) ∧
          ∀ x ∉ E, ∀ g, Quality S n P (CandidateNet.fit F x) g C (levels n) := by
  obtain ⟨S⟩ := setup F hB hB'
  obtain ⟨K,hK,hall⟩ := S.total_all
  obtain ⟨C,hC,hstat⟩ := S.list_law
  refine ⟨S,K,C,hK,hC,hall,S.program,?_⟩
  intro levels A hA hw
  filter_upwards [hstat levels A hA hw] with n hn
  refine ⟨hn.1,?_⟩
  intro P hp
  exact ⟨S.failure n P C (levels n),S.failure_measurable P n C _,hn.2 P hp,
    fun _ hx => not_not.mp hx⟩

end GraphClustering
end
