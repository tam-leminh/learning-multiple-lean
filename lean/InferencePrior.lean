module

public import InferenceLaws

/-! Which parameters and distributions are fixed under the graph prior. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Replicate GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.Cube GraphClustering.PairTest GraphClustering.Interval GraphClustering.Few
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Inference

variable {ℓ : ℕ} {i j : Fin ℓ} {g : Given} {P : Population ℓ} {U : Set (Coords ℓ)}
variable {z : Point i j g} {r K a u δ T δ₀ B₀ B₁ B₂ l D c η b : ℝ} {m n p : ℕ}
variable {h : Region P a u U z r K}


/-- The information which can be disclosed without changing the prior success bound. -/
structure Shared (P : Population ℓ) (g : Given) (a u : ℝ) (Q : Population ℓ) : Prop where
  boundary : Q.AtBoundary
  degree : Q.D = P.D
  masses : Q.π = P.π
  propensities : Q.a = P.a
  range : |Q.τ| ∈ Set.Ioo a u
  sign : 0 < Q.τ * P.τ
  negative : Q.covariance < 0
  interaction : g 0 = true → Q.τ = P.τ
  strength : g 1 = true → Q.ν = Cube.strength P (Cube.star P)
  root : g 2 = true → Cube.expect Q Q.triple.2.1 = rStar
  marginal : g 2 = true → (∑ k, ENNReal.ofReal (Q.π k) • Q.b k) = loading 1 rStar

theorem at_one (h : Region P a u U z r K) (x : Point i j g) : h.pop 1 x = h.base x := by
  unfold Region.pop changeLevel
  simp [multiplier]

theorem shared (h : Region P a u U z r K) (x : Point i j g) :
    Shared P g a u (h.pop 1 x) := by
  rw [at_one]
  have hx := h.member _ (h.inside_mem x)
  have hn : (h.base x).covariance < 0 := hx.covariance.trans_lt hx.negative
  exact ⟨hx.boundary,rfl,rfl,rfl,hx.bounds,hx.sameSign,hn,
    hx.tau_fixed,hx.nu_fixed,hx.root_fixed,hx.common⟩

theorem target_ae (h : Region P a u U z r K) (l : ℝ) :
    (fun x => (h.pop l x).covariance) =ᵐ[uniform z r] Interval.coord :=
  (in_cube z r).mono fun _ hx => h.target hx l

theorem prior_kernel [NeZero ℓ] (h : Region P a u U z r K) (m : ℕ)
    {levels : ℕ → ℝ} (hl : Tendsto levels atTop (𝓝 1)) :
    ∀ᶠ n in atTop, ∀ p : ℕ,
      Measurable (fun x => graphView (h.pop (levels n) x) m n p) ∧
      ∀ x, IsProbabilityMeasure (graphView (h.pop (levels n) x) m n p) := by
  obtain ⟨δ,T,δ₀,B₀,B₁,B₂,e⟩ := h.limits
  filter_upwards [hl.eventually_const_le (by norm_num : (1:ℝ)/2 < 1),
    hl.eventually_le_const (by norm_num : (1:ℝ) < 2),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (12*Reference.cap δ T))]
    with n hlo hhi hsize
  intro p
  have hp := graph_process e hlo hhi hsize 1 1 (1/2) p
  exact ⟨mlaw hp m,prob_law hp m⟩

theorem best_target (h : Region P a u U z r K) (l : ℝ) (m n p : ℕ) :
    best (uniform z r) (fun x => graphView (h.pop l x) m n p)
      (fun x => (h.pop l x).covariance) =
    best (uniform z r) (fun x => graphView (h.pop l x) m n p) Interval.coord := by
  funext e
  unfold best
  refine iSup_congr fun f => lintegral_congr_ae ?_
  filter_upwards [target_ae h l] with x hx
  simp only [chance,hx]

end GraphClustering.Inference
end
