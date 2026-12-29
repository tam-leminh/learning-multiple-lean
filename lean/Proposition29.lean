module

public import ReplicateGraphLaw
public import Proposition29Three

/-! Proposition 29 for the hierarchical contextual stochastic block model. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.PairTest GraphClustering.Reference GraphClustering.Probe GraphClustering.Angular GraphClustering.Likelihood
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Replicate

variable {m n p : ℕ}
variable {ℓ : ℕ} {δ T δ₀ B₀ B₁ B₂ b : ℝ}


/-- The matrix constants and the test family are uniform in both tolerances.
Each law has one experiment, used unchanged with every admissible partner. -/
theorem proposition29_graph [NeZero ℓ] (m : ℕ) [NeZero m] (hd : 0 < δ) (hs : 0 ≤ B₀)
    (h₀ : 0 < δ₀) (hT : δ₀ ≤ T) (hb : 1 ≤ b) (h₁ : B₀ < B₁) (h₂ : B₁ < B₂) (h₃ : B₂ < 1) :
    ∃ D d, 0 < D ∧ 0 < d ∧
    ∃ t : Design (graphBound b δ T D) (probeTolerance (δ/4)), TestGuarantee t ∧
    ∀ᶠ A in atTop, ∀ c₀, 0 < c₀ → c₀ ≤ 1 → ∀ levels : ℕ → ℝ, Critical levels c₀ →
      ∀ η : ℝ, 0 < η → η < 1 → ∀ W : ℝ, 0 < W →
      let ε := η/m
      let C := sizeCost δ T b ε
      0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ p, Side n p b →
        let E := fun P : Population ℓ => graphExperiment P n p δ T B₁ B₂ D d ε
        (∀ P, ∀ h : Range P δ T, P.B ≤ B₀ → InBox δ₀ T P.η → level P = levels n →
          Guarantee h (matrixEvent P n B₁ B₂ D d) (graphSet P n δ T B₁ B₂ D d ε) ε C p ∧
          Experiment.Kept (E P) m t (levels n) A η) ∧
        (∀ P Q, Partners P Q δ T → P.B ≤ B₀ → Q.B ≤ B₀ → InBox δ₀ T P.η →
          level P = levels n → Conclusion (E P) (E Q) t m (levels n) (gap P Q) (δ/4) C A c₀ W) := by
  obtain ⟨hc,D,d,hD,hD',hu⟩ := Likelihood.lemma25 (ℓ := ℓ) (G := 4) (d := 1/2)
    hd hs h₀ hT hb h₁ h₂ h₃ (by norm_num) (by norm_num)
  obtain ⟨h4,hb',_,_⟩ := graph_limits b δ T D
  obtain ⟨t,ht⟩ := corollary27_exists (by linarith : 2 ≤ graphBound b δ T D)
    (probeTolerance_pos hc)
  refine ⟨D,d,hD,hD',t,ht,?_⟩
  filter_upwards [large_A t m] with A ha
  intro c₀ hc₀ hc₀' levels hl η hη hη' W hW ε C
  obtain ⟨he,he'⟩ := per_law (m := m) hη hη'
  obtain ⟨hC,hlarge⟩ := hu ε he he'
  have hE := (graph_error hD hD' hC (by decide : 0 < 1)).1
  have hR := ready_event ha hl hc₀ hc₀' (hb.trans hb') hC hc hE hW
  refine ⟨hC,?_⟩
  filter_upwards [hlarge,direction_half C,Reference.eventually_large hd (h₀.trans_le hT)
    (Likelihood.tolerance_pos δ T he),hR] with n hlarge hd' hn hr
  intro p hp E
  have hs' := Side.mono hp hb'
  have hh := hr p hs' _ (graph_error hD hD' hC hp.hn).2
  obtain ⟨hg,hp'⟩ := hlarge p hp
  constructor
  · intro P h hB hP _
    have hgu := hg P h hB hP
    exact ⟨hgu,graph_keep hgu (hB.trans h₁.le) hη hη' hn hd' ht ha hs' hh.log _⟩
  intro P Q h hB hB' hP heq
  rw [← heq] at hh ⊢
  exact graph_conclude h (hB.trans h₁.le) (hg P h.left hB hP)
    (hg Q h.right hB' (h.same.symm ▸ hP)) (hp' P Q h hB hB' hP) hh hd' ht

end GraphClustering.Replicate
end
