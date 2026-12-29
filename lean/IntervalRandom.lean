module

public import Lemma15
public import Randomization

/-! Extension of Lemma 15 to an observation-dependent common random seed. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Replicate
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Interval

variable {Θ Ω ι : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω]
variable {μ : Measure Θ} {Q : Measure Ω} {c : Θ → ℝ} {ε : ℝ} {B : IntervalPartition ι ε}
variable {S : Type*} [MeasurableSpace S]


def lift (L : Θ → Ω → ℝ≥0∞) (x : Θ) (o : Ω × S) := L x o.1

omit [MeasurableSpace Θ] in
theorem lift_product [SFinite Q] (K : Kernel Ω S) [IsMarkovKernel K]
    {L : Θ → Ω → ℝ≥0∞} {x y : Θ} (hx : Measurable (L x)) (hy : Measurable (L y)) :
    product (Q ⊗ₘ K) (lift L) x y = product Q L x y := by
  have hm : Measurable (fun o : Ω × S => L x o.1 * L y o.1) := (hx.mul hy).comp measurable_fst
  unfold product lift
  rw [Measure.lintegral_compProd hm]
  simp only [lintegral_const,measure_univ,mul_one]

theorem interval_random [IsProbabilityMeasure μ] [SFinite Q] (K : Kernel Ω S)
    [IsMarkovKernel K] {m n J d : ℕ} {T V H R u : ℝ} {κ : ℕ → ℝ}
    {gap : Θ → Θ → ℝ} {L : Θ → Ω → ℝ≥0∞} {D : ι → Ω × S → ℝ≥0∞}
    (h : Prior μ c gap d V) (hD : Dominated μ (Q ⊗ₘ K) c B (lift L) D)
    (hm : ∀ᵐ x ∂μ, Measurable (L x)) (he : 0 < ε) (he' : ε ≤ 1)
    (hκ : κ 0 = 0) (hJ : 1 ≤ J) (hT : 0 ≤ T) (hH : 0 < H) (hR : 0 < R)
    (hE : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, Estimates (product Q L x y) m n J (gap x y) T κ H R u) :
    total (Q ⊗ₘ K) D ≤ ENNReal.ofReal (max H R * V * bound m d n J T ε u κ) := by
  refine interval_estimate h hD (hm.mono fun x hx => hx.comp measurable_fst)
    he he' hκ hJ hT hH hR ?_
  filter_upwards [hE,hm] with x hxy hx
  filter_upwards [hxy,hm] with y hh hy
  rwa [lift_product K hx hy]

end GraphClustering.Interval
end
