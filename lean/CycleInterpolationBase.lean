module

public import CycleSmooth

/-! The Stein identity (65), allowing the derivative weight Γ to depend on
the original sample even when the score vector has a singular law. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open MeasureTheory
namespace GraphClustering.Cycle

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]

def SteinIdentity (μ : Measure Ω) (X : Ω → ι → ℝ) (Γ : ι → ι → Ω → ℝ) : Prop :=
  ∀ i (ψ : (ι → ℝ) → ℝ), ContDiff ℝ 1 ψ → (∃ L : ℝ, ∀ x, |ψ x| ≤ L) →
    (∃ B : ℝ, ∀ j x, |coordDeriv j ψ x| ≤ B) →
    (∫ ω, X ω i * ψ (X ω) ∂μ) = ∑ j, ∫ ω, Γ i j ω * coordDeriv j ψ (X ω) ∂μ

end GraphClustering.Cycle
end
