module

public import Lemma15

/-! Retain both the interval estimate and the matrix guarantee for every profile in the cube. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Replicate GraphClustering.Interval GraphClustering.Cube GraphClustering.Degree GraphClustering.LocalLaw
open scoped Topology NNReal ENNReal ContDiff RealInnerProductSpace Classical
namespace GraphClustering.Early

variable {ℓ : ℕ} {i j : Fin ℓ} {g : Given} {P : Population ℓ} {U : Set (Coords ℓ)}
variable {z x y : Point i j g} {r K a u δ T δ₀ B₀ B₁ B₂ l D c ξ b η α L : ℝ}
variable {h : Region P a u U z r K} {m n p k : ℕ} {levels : ℕ → ℝ}
variable [NeZero ℓ]


theorem with_guarantee (m : ℕ) [NeZero m] (hb : 1 ≤ b)
    (e : Limits h δ T δ₀ B₀ B₁ B₂) :
    ∃ D d, 0 < D ∧ 0 < d ∧
    ∃ t : Probe.Design (graphBound b δ T D) (probeTolerance (δ/4)), Probe.TestGuarantee t ∧
    ∀ᶠ A in atTop, ∀ c₀, 0 < c₀ → c₀ ≤ 1 → ∀ levels : ℕ → ℝ, Critical levels c₀ →
      ∀ η : ℝ, 0 < η → η < 1 → ∀ W : ℝ, 0 < W →
      let C := Likelihood.sizeCost δ T b (η/m)
      0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ p, Probe.Side n p b →
        Interval.Valid (uniform z r) (graphContext P n)
          (graph h (levels n) n p δ T B₁ B₂ D d (η/m)) Interval.coord (cubeGap P)
          m (dimension ℓ g) t (levels n) (cubeCost i j g r K) A η C W c₀ ∧
        ∀ x, ∀ hx : Reference.Range (h.pop (levels n) x) δ T,
          Likelihood.Guarantee hx (matrixEvent (h.pop (levels n) x) n B₁ B₂ D d)
            (graphSet (h.pop (levels n) x) n δ T B₁ B₂ D d (η/m)) (η/m) C p := by
  obtain ⟨D,d,hD,hd,t,ht,ha⟩ := proposition29_graph (ℓ := ℓ) m e.pos e.cap e.box_pos
    e.box_le hb e.mid e.upper e.sub
  refine ⟨D,d,hD,hd,t,ht,?_⟩
  filter_upwards [ha,eventually_ge_atTop 1] with A hu hA
  intro c₀ hc hc' levels hl η he he' W hW C
  obtain ⟨hC,hh⟩ := hu c₀ hc hc' levels hl η he he' W hW
  refine ⟨hC,?_⟩
  have hr : 0 < δ/4 := by have := e.pos; positivity
  have hb' := hb.trans (graph_limits b δ T D).2.1
  let _ := uniform_prob z h.radius
  filter_upwards [hh,(clock_inf hl.1).eventually (eventually_ge_atTop 16),
    hl.1.eventually_const_le (by norm_num : (1:ℝ)/2 < 1),
    hl.1.eventually_le_const (by norm_num : (1:ℝ) < 2)] with n hn hc1 h1 h2
  intro p hp
  have hs : 0 < levels n := by linarith only [h1]
  obtain ⟨hgu,hgp⟩ := hn p hp
  refine ⟨?_,fun x hx => (hgu _ hx (e.graph _ _) e.box (h.signal hs x)).1⟩
  refine valid h.prior (size hb' hr hA hC hc1) ⟨?_,?_⟩
  · filter_upwards [in_cube z r] with x _
    exact ⟨same_context (h.eta _ x) n,
      (hgu (h.pop (levels n) x) (e.range h1 h2 x) (e.graph _ _) e.box (h.signal hs x)).2⟩
  filter_upwards [in_cube z r] with x hx
  filter_upwards [in_cube z r] with y hy
  have hxy := hgp _ _ (e.pair h1 h2 hx hy) (e.graph _ _) (e.graph _ _) e.box (h.signal hs x)
  rw [h.profile hx hy] at hxy
  exact hxy

end GraphClustering.Early
end
