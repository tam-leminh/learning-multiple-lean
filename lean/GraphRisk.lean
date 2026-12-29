module

public import GraphRule

/-! Minimax probability of error and mean squared error at a given pair of sample dimensions. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory
open scoped Classical Topology ENNReal NNReal RealInnerProductSpace ProbabilityTheory
namespace GraphClustering.GraphSample

open Inference LocalLaw

variable {ℓ m n p : ℕ} {F : Classes ℓ} {g : Cube.Given}
variable {b l t c C : ℝ}

def tail (F : Classes ℓ) (g : Cube.Given) (m n p : ℕ) (l t : ℝ) : ℝ≥0∞ :=
  ⨅ f : CandidateNet.Info → Estimator (Data m n p), ⨆ P, ⨆ _ : P ∈ F.atLevel l,
    failure (law P m n p) (f (CandidateNet.supplied g P)) P.covariance t

def squaredLoss {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (e : Estimator Ω) (c : ℝ) :
    ℝ≥0∞ :=
  ∫⁻ w, ENNReal.ofReal ((e.output w - c) ^ 2) ∂μ ⊗ₘ e.random

def mse (F : Classes ℓ) (g : Cube.Given) (m n p : ℕ) (l : ℝ) : ℝ≥0∞ :=
  ⨅ f : CandidateNet.Info → Estimator (Data m n p), ⨆ P, ⨆ _ : P ∈ F.atLevel l,
    squaredLoss (law P m n p) (f (CandidateNet.supplied g P)) P.covariance

end GraphClustering.GraphSample
end
