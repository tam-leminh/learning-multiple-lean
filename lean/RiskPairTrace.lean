module

public import RiskOverlap

/-! Separated traces for the two models, with both conditional translations computed on the common observed graph. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Replicate GraphClustering.Interval GraphClustering.Few GraphClustering.Inference GraphClustering.Cycle GraphClustering.Early GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.Reference
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.BoundaryRisk

variable {m n p j J d : ℕ}
variable {b a T A C c B R F H K V W D Δ ε η ξ r L u : ℝ}
variable {ℓ : ℕ} [NeZero ℓ] {P Q : Population ℓ} {δ B₀ B₁ B₂ δ₀ : ℝ}
variable {U V' : Set (PairTest.Vertex n ℓ)}


theorem network_trace (h : Partners P Q δ T) (hp : P.B ≤ B₁) (hq : Q.B ≤ B₁)
    (hu : MeasurableSet U)
    (hv : Likelihood.Guarantee h.right (matrixEvent Q n B₁ B₂ D c) V' ε C p)
    (hs : Separation D c C δ T n)
    (hj : (j:ℝ) ≤ clock 1 n ^ (1/8:ℝ)) (hg : spacing (j+1) < gap P Q) :
    Paired.TraceGap (network P hu (Likelihood.radius ε) p)
      (network Q hv.restricted.measurable (Likelihood.radius ε) p)
      (graphH P B₂) (graphH Q B₂) j ((1/2)/8) := by
  apply Paired.trace_gap (by norm_num : (0:ℝ) < 1/2) hg.le (hs.drift j hj)
  intro o v w _ hw
  have ht := abs_le.mp (mixed_trace h hp hq hv (graph_kept hw))
  constructor
  · linarith only [ht.1,hs.trace,overlap h]
  · linarith only [ht.2]

theorem gap_swap (h : Partners P Q δ T) (h' : Partners Q P δ T) :
    gap Q P = gap P Q := by
  rw [profile_gap h,profile_gap h',norm_sub_rev]

end GraphClustering.BoundaryRisk
end
