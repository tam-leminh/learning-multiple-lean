module

public import CycleDiag

/-! Appendix P. Weight each residual diagram by the coefficients of
the coordinates assigned to its traces. -/

@[expose] public section
noncomputable section
namespace GraphClustering.Cycle.Diag

variable {ι κ I σ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [Fintype I]

def labelled (τ : Type*) [Fintype τ] [DecidableEq τ] (M : ℕ) (mix : Bool)
    (A : I → Coordinate ι κ) (s : I → σ) (b : I → ℝ) : ℝ :=
  ∑ labels : τ → I, (∏ i, b (labels i)) *
    total M mix (A ∘ labels) (s ∘ labels) Residual

end GraphClustering.Cycle.Diag
end
