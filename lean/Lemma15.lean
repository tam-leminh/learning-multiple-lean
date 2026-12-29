module

public import IntervalPartners
public import IntervalMatrix

/-! Lemma 15 in both models, using the cube of Lemma 20 for every graph level. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Replicate GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.Cube GraphClustering.Reference
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Interval

variable {ℓ : ℕ} {i j : Fin ℓ} {g : Given} {P : Population ℓ} {U : Set (Coords ℓ)}
variable {z x y : Point i j g} {r K a u δ T δ₀ B₀ l : ℝ}
variable {B₁ B₂ b D d η : ℝ} {m n p : ℕ} {h : Region P a u U z r K} [NeZero ℓ]


def graph (h : Region P a u U z r K) (l : ℝ) (n p : ℕ)
    (δ T B₁ B₂ D d η : ℝ) (x : Point i j g) :=
  graphExperiment (h.pop l x) n p δ T B₁ B₂ D d η

/-- The constants of the cube and the reference law do not depend on
the sequence of levels. The interval width may be chosen after n. -/
theorem lemma15_graph (m : ℕ) [NeZero m] (hb : 1 ≤ b)
    (e : Limits h δ T δ₀ B₀ B₁ B₂) :
    ∃ D d, 0 < D ∧ 0 < d ∧
    ∃ t : Probe.Design (graphBound b δ T D) (probeTolerance (δ/4)), Probe.TestGuarantee t ∧
    ∀ᶠ A in atTop, ∀ c₀, 0 < c₀ → c₀ ≤ 1 → ∀ levels : ℕ → ℝ, Critical levels c₀ →
      ∀ η : ℝ, 0 < η → η < 1 → ∀ W : ℝ, 0 < W →
      let C := Likelihood.sizeCost δ T b (η/m)
      ∀ᶠ n : ℕ in atTop, ∀ p, Probe.Side n p b →
        Interval.Valid (uniform z r) (graphContext P n)
          (graph h (levels n) n p δ T B₁ B₂ D d (η/m)) coord (cubeGap P)
          m (dimension ℓ g) t (levels n) (cubeCost i j g r K) A η C W c₀ := by
  obtain ⟨D,d,hD,hd,t,ht,ha⟩ := proposition29_graph (ℓ := ℓ) m e.pos e.cap e.box_pos
    e.box_le hb e.mid e.upper e.sub
  refine ⟨D,d,hD,hd,t,ht,?_⟩
  filter_upwards [ha,eventually_ge_atTop 1] with A hu hA
  intro c₀ hc hc' levels hl η he he' W hW C
  obtain ⟨hC,hh⟩ := hu c₀ hc hc' levels hl η he he' W hW
  have hr : 0 < δ/4 := by have := e.pos; positivity
  have hb' := hb.trans (graph_limits b δ T D).2.1
  let _ := uniform_prob z h.radius
  filter_upwards [hh,(clock_inf hl.1).eventually (eventually_ge_atTop 16),
    hl.1.eventually_const_le (by norm_num : (1:ℝ)/2 < 1),
    hl.1.eventually_le_const (by norm_num : (1:ℝ) < 2)] with n hn hc1 h1 h2
  intro p hp
  have hs : 0 < levels n := by linarith only [h1]
  obtain ⟨hgu,hgp⟩ := hn p hp
  refine valid h.prior (size hb' hr hA hC hc1) ⟨?_,?_⟩
  · filter_upwards [in_cube z r] with x _
    exact ⟨same_context (h.eta _ x) n,
      (hgu (h.pop (levels n) x) (e.range h1 h2 x) (e.graph _ _) e.box (h.signal hs x)).2⟩
  filter_upwards [in_cube z r] with x hx
  filter_upwards [in_cube z r] with y hy
  have hxy := hgp _ _ (e.pair h1 h2 hx hy) (e.graph _ _) (e.graph _ _) e.box (h.signal hs x)
  rw [h.profile hx hy] at hxy
  exact hxy

end GraphClustering.Interval
end
