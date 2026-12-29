module

public import FewThree

/-! Lemma 9 and (14) in the three-group model for every measurable parameterization of the prior. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Replicate GraphClustering.Interval
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Few

variable {m n d j p : ℕ} {L b A c₀ l r V C ξ : ℝ} {levels ε : ℕ → ℝ}
variable {Θ : Type} [MeasurableSpace Θ] {θ : Θ → Three.Law} {μ : Measure Θ}


/-- Measurability of q says that the three variances are random variables
under the prior. The argument works whether or not the strength is fixed. -/
theorem lemma9_three [IsProbabilityMeasure μ] [NeZero m] (hmd : m < 2*d)
    (hq : Measurable fun x => (θ x).q) (hp : MatrixPrior μ θ d V) (hb : 1 ≤ b) :
    ∃ (t : Probe.Design (max 44 b) (probeTolerance (1/4))) (A : ℝ),
      ∀ ξ : ℝ, 0 < ξ → ξ < 1 →
      ∃ (L : ℝ) (a : ℕ → ℝ), 1 ≤ L ∧ Tendsto a atTop (𝓝 (2*ξ)) ∧
      ∀ ε : ℕ → ℝ, (∀ n, 0 < ε n) → Tendsto ε atTop (𝓝 0) →
      ∃ u : ℕ → ℝ, Tendsto u atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop, ∀ p, Probe.Side n p b → ∀ rows : Three.Rows n,
        Small μ nullContext (matrix θ rows p (ξ/m)) (matrixTarget θ) m t 1 A
          (shellBarrier m d L) (ε n) (a n) (u n) := by
  obtain ⟨t,_,ha⟩ := lemma15_three m hp hb
  obtain ⟨A,ha'⟩ := ha.exists
  obtain ⟨c₀,hc,hc',hc''⟩ := choose_excess hmd (max 44 b) A
  refine ⟨t,A,?_⟩
  intro ξ hξ hξ'
  have hl := (critical_one hc.le).1
  have hz := positive hmd
  obtain ⟨L,hL,hh⟩ := score_exclusion hmd (hb.trans (le_max_right 44 b)) hl hξ
  refine ⟨L,fun n => lost m n t ξ,hL,lost_limit m t ξ,?_⟩
  intro ε he he'
  let C := Three.constant b (Three.margin (ξ/m))
  refine ⟨_,upper_vanish t hmd hl hL hc'' V C he he',?_⟩
  filter_upwards [ha' c₀ hc hc' ξ hξ hξ' (1+slope m d) (by positivity),
    (clock_inf hl).eventually (eventually_ge_atTop L),hh,he'.eventually_le_const zero_lt_one]
    with n hv ht hn he1
  intro p hs rows
  have hq' : IsProbabilityMeasure nullContext := by unfold nullContext; infer_instance
  exact small (hv p hs rows)
    (Eventually.of_forall fun x => matrix_weights rows p (ξ/m) b x hs.hn)
    (matrix_process hq rows p _) (widen hs (le_max_right _ _)) hmd hξ hL ht hn (he n) he1

end GraphClustering.Few
end
