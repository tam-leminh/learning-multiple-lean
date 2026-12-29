module

public import GraphSweepOrder
public import GraphSweepSearch
public import GraphApprox

/-! Ordered finite graph search with the arithmetic candidate sweep and the sampled path matrices. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical ENNReal Topology RealInnerProductSpace
namespace GraphClustering.GraphSweep

open Degree LocalLaw CandidateNet Inference Cube Replicate GraphClustering.Cycle GraphInputs
open GraphSearch GraphApprox

variable {ℓ m n p R : ℕ} [NeZero ℓ] {F : Classes ℓ} {B₁ B₂ C K A l α δ : ℝ}
variable {P : Population ℓ} {ξ : Param ℓ} {g : Given} {S : Setup F B₁}
variable {vs : Fin m → PairTest.Vertex n ℓ} {ws : Fin m → Fin p → ℝ}
variable {colors : Fin m → Colors n B₂ R} [NeZero m] {levels : ℕ → ℝ}


/-- Retain the sweep order when excluding entries with zero normalization. -/
def choices (S : Setup F B₁) (B₂ : ℝ) (g : Given) (a : CandidateNet.Info)
    (colors : Fin m → Colors n B₂ R) (x : Context m n ℓ) :
    List (ℕ × Work.Packet ℓ) :=
  (tag 1 (rows S g a (x 0).1)).filter
    (fun z => decide (GraphApprox.usable F B₂ colors x z.2.1))

def estimate (S : Setup F B₁) (B₂ : ℝ) (g : Given) (a : CandidateNet.Info)
    (colors : Fin m → Colors n B₂ R) (Y : Obs m n p ℓ) : ℝ :=
  answer m (GraphApprox.value F B₂ colors Y.1) (choices S B₂ g a colors Y.1) Y.2

theorem measurable_estimate (S : Setup F B₁) (B₂ : ℝ) (g : Given)
    (a : CandidateNet.Info) (colors : Fin m → Colors n B₂ R) :
    Measurable (estimate (p := p) S B₂ g a colors) := by
  apply measurable_from_prod_countable_right
  intro x
  exact measurable_answer m (GraphApprox.value F B₂ colors x)
    (choices S B₂ g a colors x) (fun _ _ => Replicate.mscore _ _)

theorem measurable_with_colors (S : Setup F B₁) (B₂ : ℝ) (g : Given)
    (a : CandidateNet.Info) :
    Measurable (fun v : (Fin m → Colors n B₂ R) × Obs m n p ℓ =>
      estimate S B₂ g a v.1 v.2) :=
  measurable_from_prod_countable_right fun _ => measurable_estimate _ _ _ _ _

theorem listed (hc : S.computable n) (g : Given)
    (h : ∀ i, GraphApprox.Control F B₁ B₂ P (fitFirst F (context vs))
      (vs i) (ws i) (colors i) l K) :
    Listed (GraphApprox.plan S g h) (choices S B₂ g (supplied g P) colors (context vs)) := by
  intro y j e v
  change (j,e,v) ∈ choices S B₂ g (supplied g P) colors (context vs) ↔
    j ∈ Icc 1 (searchHorizon n) ∧
      e ∈ GraphApprox.entries S B₂ g (supplied g P) colors (context vs) j ∧
      v = Degree.covariance (fitFirst F (context vs)) e
  rw [choices, List.mem_filter, decide_eq_true_eq, mem_rows hc, GraphApprox.entries, mem_filter]
  simp only [fitFirst, and_left_comm, and_comm]

theorem plan_error (S : Setup F B₁) (g : Given)
    (h : ∀ i, GraphApprox.Control F B₁ B₂ P (fitFirst F (context vs))
      (vs i) (ws i) (colors i) l K) (t : ℝ) :
    error (GraphApprox.plan S g h) (choices S B₂ g (supplied g P) colors (context vs)) t =
      {z | t < |estimate S B₂ g (supplied g P) colors (observe P.ν vs ws z) - P.covariance|} := by
  unfold error estimate observe
  rfl

/-- Fixed auxiliary types enter the context along with the graphs. The draws satisfying the
uniform error bound can depend on that context. The conditional law is over feature noise. -/
theorem conditional_bound (S : Setup F B₁) (B₂ : ℝ) (g : Given)
    (hm : m = 2 * dimension ℓ g) (hC : 1 ≤ C) (hK : 1 ≤ K) (hA : 0 < A)
    (hw : Window levels A) (hα : 0 < α) (hα' : α < 1) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ {p : ℕ} [NeZero p] (P : Population ℓ),
      P ∈ F.atLevel (levels n) →
      ∀ (vs : Fin m → PairTest.Vertex n ℓ) (ws : Fin m → Fin p → ℝ)
        {R : ℕ} (colors : Fin m → Colors n B₂ R),
      let ξ := CandidateNet.fit F (vs 0).1.2.1
      Quality S n P ξ g C (levels n) →
      (∀ i, GraphApprox.Prepared F B₁ B₂ P ξ (vs i) (ws i) (levels n) K) →
      (∀ i, GraphApprox.Accurate F B₂ (vs i) (colors i)) →
      (ScaleData.law m n p).real
        {z | exp (-α * clock (levels n) n) <
          |estimate S B₂ g (supplied g P) colors (observe P.ν vs ws z) - P.covariance|} <
        (2 / π) * arcsin √α + δ := by
  have hQ := mul_pos (show (0:ℝ) < 2 by norm_num) (targetRate_pos S hC)
  have hK' : 1 ≤ K+1 := hK.trans (le_add_of_nonneg_right zero_le_one)
  have hb := search_bound (NeZero.pos m) hm hw.1 hK' (factor_lower S g) hQ hα hα' hδ
  filter_upwards [S.program, hb, window_bounds S C hK' hA hw,
    Path.Approx.small_eventually (floorNorm_pos F) K] with n hprog hn hr hs
  intro p _ P hP vs ws R colors ξ hq hd hc
  have hh := fun i => (hd i).control_approx hs (hc i)
  have hv := GraphApprox.plan_verified hr hP (g := g) (vs := vs) (ws := ws) hq hh
  have ht := GraphApprox.plan_detects hα' hr (g := g) (vs := vs) (ws := ws) hq hh
  have hlist := listed (vs := vs) (ws := ws) (colors := colors) (P := P) hprog g hh
  have hbound := hn (GraphApprox.plan S g hh) P.triple hv ht _ hlist
  rw [plan_error (vs := vs) (ws := ws) (colors := colors) S g hh] at hbound
  exact hbound

end GraphClustering.GraphSweep
end
