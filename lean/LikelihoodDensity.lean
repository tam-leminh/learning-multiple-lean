module

public import LikelihoodKernel

/-! A uniform version of the density at each angle including the conditional multiplier. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.PairTest GraphClustering.Reference GraphClustering.Probe GraphClustering.Angular
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Likelihood

variable {n p ℓ : ℕ} {δ T K H b y : ℝ} {P Q : Population ℓ}
variable {w v : E p} {g : Graph n} {a : Aux n ℓ} {x j : Fin n → Label ℓ} {z t : Fin n → ℝ}
variable {U V : Set (Vertex n ℓ)}
variable {F : Test n p ℓ} {c : ℝ≥0∞}


def constant (δ T K b H : ℝ) :=
  4*exp 3 * uniformCost δ T K + slack δ T K b H

theorem constant_bounds (hd : 0 < δ) (ht : 0 < T) (hk : 0 < K) (hb : 1 ≤ b) (hh : 0 < H) :
    4*exp 3 * uniformCost δ T K ≤ constant δ T K b H ∧
    slack δ T K b H ≤ constant δ T K b H ∧ b*H ≤ constant δ T K b H := by
  have hu := uniformCost_pos hd ht K
  have hi := heightMax_pos hd ht
  have hb' := zero_lt_one.trans_le hb
  have hp : 0 ≤ penalty δ T K := by unfold penalty; positivity
  unfold constant slack
  refine ⟨le_add_of_nonneg_right (by positivity),le_add_of_nonneg_left (by positivity),?_⟩
  exact le_trans (by linarith [mul_pos hb' hh] : b*H ≤ 3*(b*H)+4*penalty δ T K)
    (le_add_of_nonneg_left (by positivity))

theorem decay_gain (s : Size δ T K b H n p) (h : Partners P Q δ T) (y : ℝ) :
    decay p y + gain P Q δ T K b H n y ≤
    3 + Angular.exponent (level P) (gap P Q) (constant δ T K b H) (δ/4) n p y := by
  have hc := constant_bounds h.left.pos (zero_lt_one.trans_le h.left.big) s.rows.positive
    s.radial.big s.radial.pos
  have he := div_le_div_of_nonneg_right hc.2.1 (sqrt_nonneg (n:ℝ))
  rw [decay,gain,Angular.exponent]
  linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg y)]

theorem density25 [NeZero ℓ] (s : Size δ T K b H n p) (h : Partners P Q δ T)
    (hU : Restricted h.left K U) (hV : Restricted h.right K V)
    (hF : Valid F) (hc : AtAngle P Q U V H F y c) :
    angleDensity P Q U V H F y ≤
      c * envelope (level P) (gap P Q) (constant δ T K b H) (δ/4) n p y := by
  by_cases hy : y ∈ band p
  · have hg := decay_gain s h y
    have hd := h.left.pos
    have ht := zero_lt_one.trans_le h.left.big
    have he := constant_bounds hd ht s.rows.positive s.radial.big s.radial.pos
    have hu : 4 * ex 3 * ENNReal.ofReal (uniformCost δ T K) ≤
        ENNReal.ofReal (constant δ T K b H) := by
      rw [ex,← ENNReal.ofReal_ofNat (n := 4),← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal he.1
    refine (density_bound s.radial.three hy (fun _ _ hw => massAt_bound s h hU hV hF hc hw)).trans ?_
    rw [← mul_assoc,mul_assoc 4,← ex_mul]
    refine (mul_le_mul_left (mul_le_mul_right (ex_mono hg) _) _).trans ?_
    rw [ex_mul,envelope]
    refine le_trans ?_ (mul_le_mul_right (mul_le_mul' hu le_self_add) c)
    exact le_of_eq (by ac_rfl)
  · simp [angleDensity,density,hy]

structure PairBounds (P Q : Population ℓ) (U V : Set (Vertex n ℓ)) (H C r : ℝ) (p : ℕ) :
    Prop where
  measurable : ∀ F : Test n p ℓ, Valid F → Measurable (angleDensity P Q U V H F)
  law : ∀ F : Test n p ℓ, Valid F →
    angleLaw P Q U V H F = volume.withDensity (angleDensity P Q U V H F)
  support : ∀ F : Test n p ℓ, Supported p (angleDensity P Q U V H F)
  original : ∀ y, angleDensity P Q U V H (p := p) 1 y ≤
    envelope (level P) (gap P Q) C r n p y
  further : ∀ F : Test n p ℓ, Valid F → ∀ y c, AtAngle P Q U V H F y c →
    angleDensity P Q U V H F y ≤ c * envelope (level P) (gap P Q) C r n p y

theorem pair_bounds [NeZero ℓ] (s : Size δ T K b H n p) (h : Partners P Q δ T)
    (hU : Restricted h.left K U) (hV : Restricted h.right K V) :
    PairBounds P Q U V H (constant δ T K b H) (δ/4) p := by
  refine ⟨fun _ hF => mangleDensity P Q hU.measurable hV.measurable H hF,
    fun _ hF => angle_density P Q hU.measurable hV.measurable H hF (by have := s.radial.three; omega),
    fun _ _ => density_support _,?_,fun _ hF _ _ hc => density25 s h hU hV hF hc⟩
  intro y
  simpa only [one_mul] using density25 s h hU hV unit_valid (unit_angle P Q U V H y)

end GraphClustering.Likelihood
end
