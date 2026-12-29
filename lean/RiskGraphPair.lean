module

public import RiskPairTrace
public import RiskPairIntegral

/-! The paired restriction and the angular likelihood use the same two measures on the latent draws. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Replicate GraphClustering.Interval GraphClustering.Few GraphClustering.Inference GraphClustering.Cycle GraphClustering.Early GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.Reference
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.BoundaryRisk

variable {m n p j J d : ℕ}
variable {b a T A C c B R F H K V W D Δ ε η ξ r L u : ℝ}
variable {ℓ : ℕ} [NeZero ℓ] {P Q : Population ℓ} {δ B₀ B₁ B₂ δ₀ : ℝ}
variable {U V' : Set (PairTest.Vertex n ℓ)} {v : ℝ}
variable {t : Probe.Design (graphBound B δ T D) (probeTolerance (δ/4))}


theorem network_pair [NeZero m]
    (h : Partners P Q δ T) (h' : Partners Q P δ T)
    (hp : P.B ≤ B₁) (hq : Q.B ≤ B₁) (hl : level P = 1)
    (hu : Likelihood.Guarantee h.left (matrixEvent P n B₁ B₂ D c) U ε C p)
    (hv : Likelihood.Guarantee h.right (matrixEvent Q n B₁ B₂ D c) V' ε C p)
    (hh : Likelihood.Comparison P Q U V' (Likelihood.radius ε) C (δ/4) p)
    (hs : Separation D c C δ T n) (he : graphError D c C n ≤ v*Path.scale n)
    (hr : Ready t m n p 1 A 1 C (graphError D c C n) 1)
    (hx : PairedEstimate m n (graphBound B δ T D) v ((1/2)/8) (clock 1 n) K)
    (hb : 0 ≤ b) (ha : 0 ≤ a) :
    let P' := network P hu.restricted.measurable (Likelihood.radius ε) p
    let Q' := network Q hv.restricted.measurable (Likelihood.radius ε) p
    Separated (I (graphContext P n) P' Q'
      (Replicate.restrict t (testScale A n) P' (graphH P B₂) (last 1 n) (Paired.cutoff b a) (m := m))
      (Replicate.restrict t (testScale A n) Q' (graphH Q B₂) (last 1 n) (Paired.cutoff b a)))
      m (last 1 n) (gap P Q) (gaussConst C (decayRate (graphBound B δ T D) (δ/4)))
      K (clock 1 n) b a := by
  have h₀ := single25 hu.restricted.measurable hv.restricted.measurable hh.toPairBounds
  obtain ⟨h4,_,h8,hm⟩ := graph_limits B δ T D
  have hn := hr.cases.aspect.hn
  have hl' := h.matched.trans hl
  have h₁ := graph_forms h hp hu hv hn (by rw [hl]; norm_num) hs.radial h4 h8 hm
  have h₂ := graph_forms h' hq hv hu hn (by rw [hl']; norm_num) hs.radial h4 h8 hm
  rw [hl] at h₀ h₁
  rw [hl',gap_swap h h'] at h₂
  have hd := hs.signal.trans (overlap h)
  exact pair_integral h₀ h₁ h₂ hr.cases hx
    (fun _ hj hg => network_trace h hp hq hu.restricted.measurable hv hs hj hg)
    (by linarith only [hd]) he hb ha

end GraphClustering.BoundaryRisk
end
