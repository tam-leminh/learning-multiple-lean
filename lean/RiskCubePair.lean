module

public import RiskGraphPair
public import EarlyRegion

/-! Simultaneous likelihood estimates for the family on the prior cube. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Replicate GraphClustering.Interval GraphClustering.Few GraphClustering.Inference GraphClustering.Cycle GraphClustering.Early GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.Cube
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.BoundaryRisk

variable {m n p j J d : ℕ}
variable {b a T A C c B R F H K V W D Δ ε η ξ r L u : ℝ}
variable {ℓ : ℕ} [NeZero ℓ] {i i' : Fin ℓ} {g : Cube.Given} {P : Population ℓ}
variable {S : Set (Cube.Coords ℓ)} {z x y : Cube.Point i i' g}
variable {δ δ₀ B₀ B₁ B₂ M s₀ u₀ : ℝ}
variable {h : Region P s₀ u₀ S z r M}
variable {t : Probe.Design (graphBound B δ T D) (probeTolerance (δ/4))}


theorem cube_pair [NeZero m] (e : Limits h δ T δ₀ B₀ B₁ B₂)
    (hx : x ∈ Cube.cube z r) (hy : y ∈ Cube.cube z r)
    (hv : ∀ x, ∀ hx : Reference.Range (h.pop 1 x) δ T,
      Likelihood.Guarantee hx (matrixEvent (h.pop 1 x) n B₁ B₂ D c)
        (graphSet (h.pop 1 x) n δ T B₁ B₂ D c ε) ε C p)
    (hsz : Likelihood.Size δ T (Likelihood.tolerance δ T ε) B (Likelihood.radius ε) n p)
    (hC : C = Likelihood.sizeCost δ T B ε)
    (hs : Separation D c C δ T n)
    (he : graphError D c C n ≤ graphErrorBound D c C * Path.scale n)
    (hr : Ready t m n p 1 A 1 C (graphError D c C n) 1)
    (hcomp : PairedEstimate m n (graphBound B δ T D) (graphErrorBound D c C)
      ((1/2)/8) (clock 1 n) K)
    (hb : 0 ≤ b) (ha : 0 ≤ a) :
    Separated (product (reference (graphContext P n) m n p)
      (full (graph h 1 n p δ T B₁ B₂ D c ε) m t 1 A (Paired.cutoff b a)) x y)
      m (last 1 n) (cubeGap P x y) (gaussConst C (decayRate (graphBound B δ T D) (δ/4)))
        K (clock 1 n) b a := by
  subst C
  have hl : (1:ℝ)/2 ≤ 1 := by norm_num
  have hu : (1:ℝ) ≤ 2 := by norm_num
  have hp := e.pair hl hu hx hy
  have hq := e.pair hl hu hy hx
  have h₁ := hv x hp.left
  have h₂ := hv y hp.right
  have hc := Likelihood.comparison hsz hp h₁.restricted h₂.restricted
  have hres := network_pair hp hq ((e.graph _ _).trans e.mid.le) ((e.graph _ _).trans e.mid.le)
    (h.signal zero_lt_one x) h₁ h₂ hc hs he hr hcomp hb ha
  rw [← h.profile hx hy 1,← same_context (h.eta 1 x) n]
  exact hres

end GraphClustering.BoundaryRisk
end
