module

public import GaussianOrder

/-! Lean Lemma 16(i) of Appendix K. The comparison also holds for zero marginal
variances. No density or invertibility hypothesis is required. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory
open scoped Classical ENNReal Topology ProbabilityTheory
namespace GraphClustering

variable {ι Ω Ω' : Type*} [Finite ι] [MeasurableSpace Ω] [MeasurableSpace Ω']
variable {μ : Measure Ω} {ν : Measure Ω'} {X : Ω → ι → ℝ} {Y : Ω' → ι → ℝ}

theorem lemma16_first (hX : HasGaussianLaw X μ) (hY : HasGaussianLaw Y ν)
    (hx : ∀ i, (∫ ω, X ω i ∂μ) = 0) (hy : ∀ i, (∫ ω, Y ω i ∂ν) = 0)
    (heq : ∀ i, (∫ ω, (X ω i)^2 ∂μ) = ∫ ω, (Y ω i)^2 ∂ν)
    (hle : ∀ i j, i ≠ j → (∫ ω, X ω i * X ω j ∂μ) ≤ ∫ ω, Y ω i * Y ω j ∂ν)
    (a : ι → ℝ) :
    μ {ω | ∀ i, X ω i ≤ a i} ≤ ν {ω | ∀ i, Y ω i ≤ a i} := by
  have := hX.isProbabilityMeasure
  have := hY.isProbabilityMeasure
  rw [← ofReal_measureReal, ← ofReal_measureReal (μ := ν)]
  exact ENNReal.ofReal_le_ofReal (GaussianOrder.rectangle hX hY hx hy heq hle a)

end GraphClustering
end
