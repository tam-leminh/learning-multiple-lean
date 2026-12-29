module

public import Degree
public import DegreeMass

/-! Profile coordinates in (8) for the finite mixture of Appendix O. -/

@[expose] public section
noncomputable section

namespace GraphClustering.Degree

abbrev Triple (ℓ : ℕ) := (Fin ℓ → ℝ) × (Fin ℓ → ℝ) × ℝ
abbrev Coord := ℕ ⊕ ℕ × ℕ × ℕ

variable {ℓ : ℕ}

/-- Average over the conditional propensity distribution at degree k. -/
def avg (η : Param ℓ) (v : Fin ℓ → ℝ) (k : ℕ) : ℝ :=
  ∑ i, posterior η k i * v i

/-- The enlarged parameter set of Appendix O. A lower bound on |t|
is needed separately for the inverse map. -/
structure Admissible (η : Param ℓ) (τ B : ℝ) (e : Triple ℓ) : Prop where
  q_nonneg : ∀ i, 0 ≤ e.1 i
  q_le : ∀ i, e.1 i ≤ 4
  r_nonneg : ∀ i, 0 ≤ e.2.1 i
  r_le : ∀ i, e.2.1 i ≤ 2
  r_sq_le : ∀ i, e.2.1 i ^ 2 ≤ e.1 i
  total : ∑ i, η.1 i * e.1 i = 1
  avg_min : 1 / 8 ≤ ∑ i, η.1 i * e.2.1 i
  abs_le : |e.2.2| ≤ τ
  subcritical : cg η * e.2.2 ^ 2 ≤ B

/-- An index on the left is a vertex degree. On the right, (n,k,l)
represents a path of length n+1 with endpoint degrees k,l. Degree-zero
endpoints give zero coordinates since sizeMass η 0 = 0. -/
def raw (η : Param ℓ) (e : Triple ℓ) : Coord → ℝ
  | .inl k => Real.sqrt (mass η k) * avg η e.1 k
  | .inr (n,k,l) =>
    Real.sqrt (mean η * cg η ^ n) * e.2.2 ^ (n + 1) *
      Real.sqrt (sizeMass η k * sizeMass η l) * avg η e.2.1 k * avg η e.2.1 l

def rawNorm (η : Param ℓ) (e : Triple ℓ) : ℝ :=
  Real.sqrt (∑' i, raw η e i ^ 2)

def profile (η : Param ℓ) (e : Triple ℓ) (i : Coord) : ℝ :=
  raw η e i / rawNorm η e

end GraphClustering.Degree
end
