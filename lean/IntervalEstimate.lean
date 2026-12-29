module

public import IntervalPrices

/-! Finite-sample form of the interval estimate with one constant for all three contributions. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Replicate
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Interval

variable {Θ Ω ι : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω]
variable {μ : Measure Θ} {Q : Measure Ω} {c : Θ → ℝ} {ε : ℝ} {B : IntervalPartition ι ε}
variable {m n J d j : ℕ} {T V u H R Δ : ℝ} {κ : ℕ → ℝ} {a : ℝ≥0∞}
variable {gap : Θ → Θ → ℝ} {L : Θ → Ω → ℝ≥0∞} {D : ι → Ω → ℝ≥0∞}


theorem interval_estimate [IsProbabilityMeasure μ]
    (h : Prior μ c gap d V) (hD : Dominated μ Q c B L D)
    (hm : ∀ᵐ x ∂μ, Measurable (L x)) (he : 0 < ε) (he' : ε ≤ 1)
    (hκ : κ 0 = 0) (hJ : 1 ≤ J) (hT : 0 ≤ T) (hH : 0 < H) (hR : 0 < R)
    (hE : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, Estimates (product Q L x y) m n J (gap x y) T κ H R u) :
    total Q D ≤ ENNReal.ofReal (max H R * V * bound m d n J T ε u κ) := by
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (charge he hH hR h.positive hT m n d J u κ))
  refine integrated h hD hm he he' (fun j _ => (price_pos hT hH hR m n J u κ j).le) ?_
  filter_upwards [hE] with x hx
  exact hx.mono fun _ hy => priced hy hκ hJ

theorem likelihood_estimate [IsProbabilityMeasure μ] [SFinite Q]
    (h : Prior μ c gap d V) (hm : ∀ᵐ x ∂μ, Measurable (L x))
    {K : Θ × Ω → ℝ≥0∞} (hK : Measurable K) (hred : ∀ᵐ x ∂μ, ∀ᵐ o ∂Q, K (x,o) ≤ L x o)
    (B : IntervalPartition ι ε) (he : 0 < ε) (he' : ε ≤ 1)
    (hκ : κ 0 = 0) (hJ : 1 ≤ J) (hT : 0 ≤ T) (hH : 0 < H) (hR : 0 < R)
    (hE : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, Estimates (product Q L x y) m n J (gap x y) T κ H R u) :
    (∑' i, ∫⁻ o, (B.likelihood μ c K i o)^2 ∂Q) ≤
      ENNReal.ofReal (max H R * V * bound m d n J T ε u κ) :=
  interval_estimate h (dominated_likelihood hK hred c B) hm he he' hκ hJ hT hH hR hE

end GraphClustering.Interval
end
