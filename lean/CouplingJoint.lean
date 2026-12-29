module

public import CouplingMixed

/-! The simultaneous comparison (67) under the original replicate and comparison laws. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Cycle
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Coupling

variable {n M : ℕ} {I σ κ : Type} [Fintype I] [Fintype σ] [Fintype κ]
variable {A : I → Coordinate (Fin n) κ} {s : I → σ} {u C C₀ L η : ℝ}
variable [DecidableEq I] [DecidableEq σ] [DecidableEq κ]


abbrev Sources (σ κ : Type) (n M : ℕ) :=
  Blocks σ n κ × (comparisonIndex (Fin n) σ M → ℝ)

def Coupled (ρ : Measure (Sources σ κ n M)) :=
  Joint (blocks σ n κ) (noise (comparisonIndex (Fin n) σ M)) ρ

def failure (M : ℕ) (A : I → Coordinate (Fin n) κ) (s : I → σ) (u : ℝ) :=
  discrepancy (shifted M A s) (plain M A s) (comparisonGaussian M A s) u

def cost (C q a η u : ℝ) :=
  (4 * scoreConstant C * 4^5 * a) * q^2 / η^2 +
    4*q*exp (-(u^2)/(18*η^2)) + 576*scoreConstant C*q*a/u^2

/-- Both scores are functions of the very same array of Gaussian matrices.
The second marginal retains the entire original Gaussian source. -/
theorem simultaneous (h : ScoreBounds M C C₀ L A s) (hlog : 2 ≤ C₀*log n)
    (hη : 0 < η) :
    ∃ ρ, Coupled ρ ∧ ∀ u : ℝ, 0 < u →
      ρ.real (failure M A s u) ≤ cost C (Fintype.card I) (cycleError M n L) η u := by
  let _ : IsProbabilityMeasure (noise (comparisonIndex (Fin n) σ M)) := by
    unfold noise; infer_instance
  obtain ⟨ρ,hρ,hu⟩ := smoothed_coupling (blocks σ n κ) (noise (comparisonIndex (Fin n) σ M))
    (mshifted M A s) (mplain M A s) (measurable_comparisonGaussian M A s) hη
  refine ⟨ρ,hρ,fun u hu' => (hu u hu').trans ?_⟩
  rw [plain_law]
  exact add_le_add (add_le_add (h.smooth η hη) le_rfl) (mixed_bound h hlog hu')

end GraphClustering.Coupling
end
