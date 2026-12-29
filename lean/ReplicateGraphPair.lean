module

public import ReplicateGraph
public import ReplicateAngles

/-! The graph model supplies the single-angle law of the product comparison. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.PairTest GraphClustering.Reference GraphClustering.Probe GraphClustering.Angular GraphClustering.Likelihood
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Replicate

variable {m n p : ℕ}
variable {ℓ : ℕ} {δ T K H C d ε : ℝ} {P Q : Population ℓ}
variable {U V A : Set (Vertex n ℓ)} {hU : MeasurableSet U} {hV : MeasurableSet V}
variable [NeZero ℓ]

theorem graph_pair_fixed (P Q : Population ℓ) (hU : MeasurableSet U) (hV : MeasurableSet V)
    (H : ℝ) (g : Graph n) (a : Aux n ℓ) (w v : E p) (x j : Mark n ℓ) :
    pairWeight (network P hU H p) (network Q hV H p) (some (g,a)) ((w,x),(v,j)) =
      Likelihood.integrated P Q U V H 1 w v g a x.1 x.2 j.1 j.2 := by
  rw [integrated_eq P Q U V H unit_valid]
  by_cases hu : Keep U H g a w x.1 x.2 <;> by_cases hv : Keep V H g a v j.1 j.2 <;>
    simp [pairWeight,network,graphWeight,graphEvent,Set.indicator,hu,hv,inner_eq,conditional]

theorem graph_packed (P Q : Population ℓ) (hU : MeasurableSet U) (hV : MeasurableSet V)
    (H : ℝ) (w v : E p) :
    (∫⁻ o, Replicate.packed (graphMark P) (graphMark Q)
      (pairWeight (network P hU H p) (network Q hV H p)) o (w,v) ∂graphContext P n) =
      massAt P Q U V H 1 w v := by
  have hn : Replicate.packed (graphMark P) (graphMark Q)
      (pairWeight (network P hU H p) (network Q hV H p)) none (w,v) = 0 := by
    simp [Replicate.packed,pairWeight,network,graphWeight,Set.indicator,graphEvent]
  rw [context_int P hn,massAt_packed P Q hU hV H unit_valid (w,v)]
  refine congrArg (shared P) (funext fun g => funext fun a => ?_)
  exact lintegral_congr fun x => graph_pair_fixed P Q hU hV H g a w v x.1 x.2

def single25 (hU : MeasurableSet U) (hV : MeasurableSet V) (h : PairBounds P Q U V H C d p) :
    Single (graphContext P n) (network P hU H p) (network Q hV H p)
      (level P) (gap P Q) C d where
  d := angleDensity P Q U V H 1
  md := h.measurable _ unit_valid
  support := h.support _
  bound := h.original
  image := by
    rw [← h.law _ unit_valid]
    exact angle_image (μ := graphMark P) (ν := graphMark Q)
      (mpairWeight (network P hU H p) (network Q hV H p))
      (graph_packed P Q hU hV H)


end GraphClustering.Replicate
end
