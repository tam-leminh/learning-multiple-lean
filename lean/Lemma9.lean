module

public import FewMatrices
public import Lemma9Three

/-! Lemma 9 in the graph model. Fix the cube and the allowable excess before the exclusion tolerance. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Replicate GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.Cube GraphClustering.PairTest GraphClustering.Interval
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Few

variable {ℓ : ℕ} {i j : Fin ℓ} {g : Given} {P : Population ℓ} {U : Set (Coords ℓ)}
variable {z : Point i j g} {r K a u δ T δ₀ B₀ B₁ B₂ l D c η b : ℝ} {m n p : ℕ}
variable {h : Region P a u U z r K}
variable [NeZero ℓ]


/-- Works with any cube of Lemma 20. The same cutoff works for all
positive widths tending to zero, uniformly on the aspect ratio band. -/
theorem lemma9_graph [NeZero m] (hmd : m < 2*dimension ℓ g)
    (e : Limits h δ T δ₀ B₀ B₁ B₂) (hb : 1 ≤ b) :
    ∃ (D c : ℝ) (t : Probe.Design (graphBound b δ T D) (probeTolerance (δ/4))) (A c₀ : ℝ),
      0 < c₀ ∧ c₀ ≤ 1 ∧ ∀ levels : ℕ → ℝ, Critical levels c₀ →
      ∀ ξ : ℝ, 0 < ξ → ξ < 1 →
      ∃ (L : ℝ) (a' : ℕ → ℝ), 1 ≤ L ∧ Tendsto a' atTop (𝓝 (2*ξ)) ∧
      ∀ ε : ℕ → ℝ, (∀ n, 0 < ε n) → Tendsto ε atTop (𝓝 0) →
      ∃ u' : ℕ → ℝ, Tendsto u' atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop, ∀ p, Probe.Side n p b →
        Small (uniform z r) (graphContext P n)
          (graph h (levels n) n p δ T B₁ B₂ D c (ξ/m)) Interval.coord m t (levels n) A
          (shellBarrier m (dimension ℓ g) L) (ε n) (a' n) (u' n) := by
  obtain ⟨D,c,_,_,t,_,ha⟩ := lemma15_graph m hb e
  obtain ⟨A,ha'⟩ := ha.exists
  obtain ⟨c₀,hc,hc',hc''⟩ := choose_excess hmd (graphBound b δ T D) A
  refine ⟨D,c,t,A,c₀,hc,hc',?_⟩
  intro levels hl ξ hξ hξ'
  have hz := positive hmd
  have hb' := (graph_limits b δ T D).2.1
  obtain ⟨L,hL,hh⟩ := score_exclusion hmd (hb.trans hb') hl.1 hξ
  refine ⟨L,fun n => lost m n t ξ,hL,lost_limit m t ξ,?_⟩
  intro ε he he'
  let C := Likelihood.sizeCost δ T b (ξ/m)
  refine ⟨_,upper_vanish t hmd hl.1 hL hc'' (cubeCost i j g r K) C he he',?_⟩
  let _ := uniform_prob z h.radius
  filter_upwards [ha' c₀ hc hc' levels hl ξ hξ hξ' (1+slope m (dimension ℓ g)) (by positivity),
    (clock_inf hl.1).eventually (eventually_ge_atTop L),hh,he'.eventually_le_const zero_lt_one,
    hl.1.eventually_const_le (by norm_num : (1:ℝ)/2 < 1),
    hl.1.eventually_le_const (by norm_num : (1:ℝ) < 2),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (12*Reference.cap δ T))]
    with n hv ht hn he1 hlo hhi hsize
  intro p hs
  exact small (hv p hs)
    ((in_cube z r).mono fun _ hx => graph_weights e hlo hhi hx b D c (ξ/m) n p)
    (graph_process e hlo hhi hsize D c (ξ/m) p) (widen hs hb') hmd hξ hL ht hn (he n) he1

end GraphClustering.Few
end
