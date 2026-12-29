module

public import PathSamplerFit

/-! Fixed-parameter estimates for the walk expansion in
Appendix N. No unit-mean condition is imposed on the comparison measure. -/

@[expose] public section
noncomputable section
namespace GraphClustering.Path.Basis

open MeasureTheory Filter Real Degree

def loadingTriple {ℓ : ℕ} (Q : Fin ℓ → Measure ℝ) (τ : ℝ) : Triple ℓ :=
  (fun i => ∫ x, x ∂Q i, fun i => ∫ x, √x ∂Q i, τ)

/-- Five means and the individual deletion moments, uniformly over all
comparison laws and all bounded degree functions in the interaction window.
The moment order is chosen before the constants. -/
def WalkMoments (ℓ : ℕ) [NeZero ℓ] (δ R B₂ G ρ : ℝ) : Prop :=
  ∀ b : ℕ, 0 < b → ∃ D c W : ℝ, 0 ≤ D ∧ 0 ≤ c ∧ 0 ≤ W ∧
    ∀ᶠ n : ℕ in atTop, ∀ (θ : Param ℓ) (τ : ℝ), InBox δ R θ →
      |τ| ≤ 1 - ρ → cg θ * τ^2 ≤ B₂ →
    ∀ (Q : Fin ℓ → Measure ℝ) [∀ i, IsProbabilityMeasure (Q i)],
      (∀ i, ∀ᵐ x ∂Q i, x ∈ Set.Icc (0:ℝ) 2) →
    ∀ L : ℕ, 1 ≤ L → (n:ℝ) * B₂^(3*L) ≤ 1 →
      (1 < L → 1 < (n:ℝ) * B₂^(3*(L-1))) →
      (∀ e : Candidate → Candidate, (∀ i, Bounded (min 1 (√(B₂ / cg θ))) G (e i)) →
        MeanBounds n θ τ Q L (fromTriple θ (loadingTriple Q τ)) e D c) ∧
      (∀ z ∈ orders, LossBounds n θ τ Q z.1 z.2 (degreeCutoff n) L
        (min 1 (√(B₂ / cg θ))) b W)

end GraphClustering.Path.Basis
end
