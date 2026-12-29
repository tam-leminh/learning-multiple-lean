module

public import GraphRandomRisk
public import UniformFour

/-! Uniform arithmetic implementation of the graph bound throughout the
window, including the levels just above one. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.Inference GraphClustering.PairTest GraphClustering.Replicate GraphClustering.GraphApprox GraphClustering.Path.Color GraphClustering.GraphSample GraphClustering.GraphRandom
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Uniform


variable {ℓ m : ℕ} {g : Cube.Given}

/-- Lemma 7(i), Lemma 8(i) in the paper. One finite-bit rule for all exponents
and all admissible sequences of levels in the full window. -/
theorem lemma7_i (F : Classes ℓ) (hm : m = 2 * Cube.dimension ℓ g) :
    letI : NeZero ℓ := ⟨by have := F.size; omega⟩
    letI : NeZero m := ⟨by rw [hm]; exact (minimum_pos F g).ne'⟩
    ∃ (B₁ B₂ : ℝ) (S : CandidateNet.Setup F B₁) (k : ℕ),
      let f : GraphSample.Rule m := GraphRandom.rule S B₂ g k
      (∃ A d : ℕ, ∀ᶠ n : ℕ in atTop, ∃ h : UniformLayout.Ready n k B₂, ∀ p : ℕ,
        let c := UniformFour.code F g m p h
        ∀ (a : CandidateNet.Info) (Y : Data m n p) (w : SeedBits m n B₂ k),
          c.Safe S a Y w.1 w.2 ∧ c.run S a Y w.1 w.2 = (f a n p).output (Y,w) ∧
          c.work S a Y k ≤ A * (n+p+1)^d) ∧
      GraphSample.ArcBound F g f := by
  let _ : NeZero ℓ := ⟨by have := F.size; omega⟩
  let _ : NeZero m := ⟨by rw [hm]; exact (minimum_pos F g).ne'⟩
  obtain ⟨B₁,h₁,h₁'⟩ := exists_between F.limit_lt
  obtain ⟨B₂,h₂,h₂'⟩ := exists_between h₁'
  obtain ⟨S⟩ := CandidateNet.setup F h₁ h₁'
  have h₀ := (CandidateNet.limits F).2.2.trans (h₁.trans h₂)
  obtain ⟨k,_,hk⟩ := GraphRandom.choose F h₀ h₂'
  refine ⟨B₁,B₂,S,k,?_,?_⟩
  · exact UniformFour.full S h₀ h₂' g m k
  exact GraphRandom.arc S h₂ h₂' hm (hk.mono fun _ h => h.2)

end GraphClustering.Uniform
end
