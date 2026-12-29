module

public import LikelihoodReference

/-! One event per population and all observation and density statements for eligible pairs. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.PairTest GraphClustering.Reference GraphClustering.Probe GraphClustering.Angular
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Likelihood

variable {n p ℓ : ℕ} {δ T K H b y : ℝ} {P Q : Population ℓ}
variable {w v : E p} {g : Graph n} {a : Aux n ℓ} {x j : Fin n → Label ℓ} {z t : Fin n → ℝ}
variable {U V : Set (Vertex n ℓ)}
variable {F : Test n p ℓ} {c : ℝ≥0∞}
variable {ε : ℝ} {A : Set (Vertex n ℓ)}
variable {C r B₁ B₂ G d D c₀ : ℝ}


def chosen [NeZero ℓ] (P : Population ℓ) (δ T K : ℝ) (A : Set (Vertex n ℓ)) :=
  if h : Range P δ T then initial h K A else ∅

def sizeCost (δ T b ε : ℝ) :=
  constant δ T (tolerance δ T ε) b (radius ε)

theorem sizeCost_pos (hd : 0 < δ) (ht : 0 < T) (hb : 1 ≤ b) (he : 0 < ε) (he' : ε < 1) :
    0 < sizeCost δ T b ε := by
  have hr := radius_pos he he'
  have hu := (constant_bounds hd ht (tolerance_pos δ T he) hb hr).2.2
  exact (mul_pos (zero_lt_one.trans_le hb) hr).trans_le hu

structure Guarantee [NeZero ℓ] (h : Range P δ T) (A U : Set (Vertex n ℓ))
    (ε C : ℝ) (p : ℕ) : Prop where
  restricted : Restricted h (tolerance δ T ε) U
  subset : U ⊆ A
  event_meas : MeasurableSet (event U (radius ε) p)
  prob : IsProbabilityMeasure (drawLaw P n p)
  retained : ENNReal.ofReal (1-ε) ≤ drawLaw P n p (event U (radius ε) p)
  norm : ∀ a ∈ event U (radius ε) p, |‖Three.U a.1‖^2-1| ≤ C/√n
  mass : (∫⁻ r, extend (L P U (radius ε) (p := p) 1) r ∂base P n p) =
    drawLaw P n p (event U (radius ε) p)
  obs : ∀ f : Extra n p ℓ, Good f → ∀ u : Obs n p ℓ → ℝ≥0∞, Measurable u →
    (∫⁻ r, extend (L P U (radius ε) f) r * u r ∂base P n p) =
      ∫⁻ r, trueTest P U (radius ε) (further f (fun g a Y => u (some (g,a),Y))) r ∂drawLaw P n p

structure Comparison (P Q : Population ℓ) (U V : Set (Vertex n ℓ)) (H C r : ℝ) (p : ℕ) :
    Prop extends PairBounds P Q U V H C r p where
  common : base Q n p = base P n p
  product : ∀ f k : Extra n p ℓ, Good f → Good k →
    (∫⁻ r, extend (L P U H f) r * extend (L Q V H k) r ∂base P n p) =
      ∫⁻ y, angleDensity P Q U V H (both f k) y

theorem guarantee [NeZero ℓ] (he : 0 < ε) (he' : ε < 1)
    (s : Size δ T (tolerance δ T ε) b (radius ε) n p) (h : Range P δ T)
    (hma : MeasurableSet A) (ha : Empirical.law P n Aᶜ ≤ ENNReal.ofReal (ε/3)) :
    Guarantee h A (chosen P δ T (tolerance δ T ε) A) ε (sizeCost δ T b ε) p := by
  rw [chosen,dite_eq_left h]
  have hr := restricted_initial h (tolerance δ T ε) hma
  refine ⟨hr,Set.inter_subset_left,mevent hr.measurable _ _,s.prob h,
    event_prob he he' s h hma ha,?_,base_mass s.rows h hr.measurable _ _,
    fun _ hf _ hu => base_observation s.rows h hr.measurable _ hf hu⟩
  intro a ha
  have hw : Three.Radial (radius ε) a.1 := ha.1
  have hc := constant_bounds h.pos (zero_lt_one.trans_le h.big) s.rows.positive
    s.radial.big s.radial.pos
  exact (hw.compare s.radial.hn s.radial.hp s.radial.big s.radial.aspect
    s.radial.pos.le).trans (div_le_div_of_nonneg_right hc.2.2 (sqrt_nonneg _))

theorem comparison [NeZero ℓ] (s : Size δ T (tolerance δ T ε) b (radius ε) n p)
    (h : Partners P Q δ T) (hU : Restricted h.left (tolerance δ T ε) U)
    (hV : Restricted h.right (tolerance δ T ε) V) :
    Comparison P Q U V (radius ε) (sizeCost δ T b ε) (δ/4) p := by
  refine ⟨pair_bounds s h hU hV,base_same h.same n p,
    fun _ _ hf hk => base_product P Q hU.measurable hV.measurable _ hf hk ?_⟩
  have := s.radial.three
  omega

end GraphClustering.Likelihood
end
