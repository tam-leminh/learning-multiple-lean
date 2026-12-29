module

public import GraphSearchPlan

/-! Conditional graph search in Lemma 7(i). The parameters for the theorem are fixed
before n. The event is an error of the same measurable estimator for all levels and tolerances. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical ENNReal Topology RealInnerProductSpace
namespace GraphClustering.GraphSearch

open Degree LocalLaw CandidateNet Inference Cube Replicate GraphClustering.Cycle MatrixSearch GraphInputs

variable {ℓ m n p : ℕ} [NeZero ℓ] {F : Classes ℓ} {B₁ B₂ C K A l α δ : ℝ}
variable {P : Population ℓ} {ξ : Param ℓ} {g : Given} {S : Setup F B₁}
variable {vs : Fin m → PairTest.Vertex n ℓ} {ws : Fin m → Fin p → ℝ}
variable [NeZero m] {levels : ℕ → ℝ}

theorem conditional_bound (S : Setup F B₁) (B₂ : ℝ) (g : Given)
    (hm : m = 2 * dimension ℓ g) (hC : 1 ≤ C) (hK : 1 ≤ K) (hA : 0 < A)
    (hw : Window levels A) (hα : 0 < α) (hα' : α < 1) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ {p : ℕ} [NeZero p] (P : Population ℓ),
      P ∈ F.atLevel (levels n) →
      ∀ (vs : Fin m → PairTest.Vertex n ℓ) (ws : Fin m → Fin p → ℝ),
      let ξ := CandidateNet.fit F (vs 0).1.2.1
      Quality S n P ξ g C (levels n) →
      (∀ i, Control F B₁ B₂ P ξ (vs i) (ws i) (levels n) K) →
      (ScaleData.law m n p).real
        {z | exp (-α * clock (levels n) n) <
          |estimate S B₂ g (supplied g P) (observe P.ν vs ws z) - P.covariance|} <
        (2 / π) * arcsin √α + δ := by
  have hQ := mul_pos (show (0:ℝ) < 2 by norm_num) (targetRate_pos S hC)
  have hb := General.search_bound (NeZero.pos m) hm hw.1 hK (factor_lower S g) hQ hα hα' hδ
  filter_upwards [hb, window_bounds S C hK hA hw] with n hn hr
  intro p _ P hP vs ws ξ hq hh
  have hv := plan_verified hr hP (g := g) (vs := vs) (ws := ws) hq hh
  have hd := plan_detects hα' hr (g := g) (vs := vs) (ws := ws) hq hh
  have ht := hn (plan S g hh) P.triple hv hd
  exact ht

end GraphClustering.GraphSearch
end
