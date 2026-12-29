module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! The finite Poisson mixture in Appendix N, equation (30). -/

@[expose] public section
noncomputable section

namespace GraphClustering.Degree

abbrev Param (ℓ : ℕ) := (Fin ℓ → ℝ) × (Fin ℓ → ℝ)
variable {ℓ : ℕ}

/-- One common lower bound δ for the weights, rates and gaps, and a rate cap R.
The distance on Param is the maximum over the weight and rate coordinates. -/
structure InBox (δ R : ℝ) (η : Param ℓ) : Prop where
  weight : ∀ i, δ ≤ η.1 i
  weight_le : ∀ i, η.1 i ≤ 1
  total : ∑ i, η.1 i = 1
  rate : ∀ i, δ ≤ η.2 i
  rate_le : ∀ i, η.2 i ≤ R
  gap : ∀ i j, i < j → η.2 i + δ ≤ η.2 j

def phi (y : ℝ) (k : ℕ) : ℝ := Real.exp (-y) * y ^ k / k.factorial
def mean (η : Param ℓ) : ℝ := ∑ i, η.1 i * η.2 i
def mass (η : Param ℓ) (k : ℕ) : ℝ := ∑ i, η.1 i * phi (η.2 i) k
def sizeMass (η : Param ℓ) (k : ℕ) : ℝ := k * mass η k / mean η
def posterior (η : Param ℓ) (k : ℕ) (i : Fin ℓ) : ℝ :=
  η.1 i * phi (η.2 i) k / mass η k
def first (η : Param ℓ) : Fin (2*ℓ) → ℝ := fun k => mass η k.val

end GraphClustering.Degree
end
