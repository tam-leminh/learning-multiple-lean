module

public import InferenceBound

/-! Unrestricted distributions in both models. Auxiliary draws may be revealed to the estimator. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Replicate GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.Cube GraphClustering.PairTest GraphClustering.Interval GraphClustering.Few
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Inference

variable {ℓ : ℕ} {i j : Fin ℓ} {g : Given} {P : Population ℓ} {U : Set (Coords ℓ)}
variable {z : Point i j g} {r K a u δ T δ₀ B₀ B₁ B₂ l D c η b : ℝ} {m n p : ℕ}
variable {h : Region P a u U z r K}


def observeLaw {G X : Type} [MeasurableSpace G] [MeasurableSpace X]
    (ρ : Measure (G × X)) (M : X → Angular.Data n p) (m : ℕ) : Measure (View G m n p) :=
  ((iid m ρ).prod (standard m n p)).map
    (fun z => (ctx z.1,z.2 + fun i => M (lat z.1 i)))

def graphView (P : Population ℓ) (m n p : ℕ) : Measure (View (Likelihood.Visible n ℓ) m n p) :=
  observeLaw (graphSource P n p)
    (fun x : Hidden n p ℓ => Likelihood.signal P x.1 x.2.1 x.2.2) m

def groupView (rows : Three.Rows n) (θ : Three.Law) (m p : ℕ) : Measure (View Unit m n p) :=
  observeLaw (groupSource p n) (fun x => Three.M rows θ x.1 x.2) m

theorem group_data {Θ : Type} (θ : Θ → Three.Law) (rows : Three.Rows n) (m p : ℕ) (η : ℝ) :
    dataLaw (matrix θ rows p η) m = fun x => groupView rows (θ x) m p := rfl

theorem graph_data [NeZero ℓ] (h : Region P a u U z r K) (m n p : ℕ)
    (l δ T B₁ B₂ D c η : ℝ) :
    dataLaw (graph h l n p δ T B₁ B₂ D c η) m =
      fun x => graphView (h.pop l x) m n p := rfl

/-- The estimator supremum may vary with the level and the aspect ratio.
The graph observations include the auxiliary integer draws. -/
theorem graph_necessity [NeZero ℓ] [NeZero m] (h : Region P a u U z r K)
    (hmd : m < 2*dimension ℓ g) (hb : 1 ≤ b) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ levels : ℕ → ℝ, Critical levels c₀ →
      ∀ ε : ℕ → ℝ, (∀ n, 0 < ε n) → Tendsto ε atTop (𝓝 0) →
      Tendsto (fun n => ⨆ p : ℕ, ⨆ _ : Probe.Side n p b,
        best (uniform z r) (fun x => graphView (h.pop (levels n) x) m n p) Interval.coord (ε n))
        atTop (𝓝 0) := by
  obtain ⟨δ,T,δ₀,B₀,B₁,B₂,e⟩ := h.limits
  obtain ⟨D,c,t,A,c₀,hc,_,hh⟩ := lemma9_graph hmd e hb
  let _ := uniform_prob z h.radius
  refine ⟨c₀,hc,?_⟩
  intro levels hl ε he he'
  apply best_vanish
  intro ξ hξ hξ'
  obtain ⟨L,a',_,ha,hu⟩ := hh levels hl ξ hξ hξ'
  obtain ⟨u',hv,hn⟩ := hu ε he he'
  refine ⟨a',u',ha,hv,?_⟩
  filter_upwards [hn] with n hs
  refine iSup_le fun p => iSup_le fun hp => ?_
  have hbound := best_bound (hs p hp) h.prior.target (he n)
  rwa [graph_data] at hbound

theorem group_necessity {Θ : Type} [MeasurableSpace Θ] {μ : Measure Θ}
    [IsProbabilityMeasure μ] {θ : Θ → Three.Law} {d : ℕ} {V : ℝ} [NeZero m]
    (hmd : m < 2*d) (hq : Measurable fun x => (θ x).q) (hp : MatrixPrior μ θ d V)
    (hb : 1 ≤ b) (ε : ℕ → ℝ) (he : ∀ n, 0 < ε n) (he' : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => ⨆ p : ℕ, ⨆ _ : Probe.Side n p b, ⨆ rows : Three.Rows n,
      best μ (fun x => groupView rows (θ x) m p) (matrixTarget θ) (ε n)) atTop (𝓝 0) := by
  obtain ⟨t,A,hh⟩ := lemma9_three hmd hq hp hb
  apply best_vanish
  intro ξ hξ hξ'
  obtain ⟨L,a',_,ha,hu⟩ := hh ξ hξ hξ'
  obtain ⟨u',hv,hn⟩ := hu ε he he'
  refine ⟨a',u',ha,hv,?_⟩
  filter_upwards [hn] with n hs
  refine iSup_le fun p => iSup_le fun hside => iSup_le fun rows => ?_
  have hbound := best_bound (hs p hside rows) hp.target (he n)
  rwa [group_data] at hbound

end GraphClustering.Inference
end
