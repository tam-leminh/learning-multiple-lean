module

public import ThreeIntegral
public import AngleEnvelope

/-! Lemma 28. A single restriction, simultaneous form estimates and a pointwise density bound. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real InnerProductSpace ContinuousLinearMap GraphClustering.Probe GraphClustering.Angular
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Three

variable {n p : ℕ}
variable (r : Rows n) (θ ϕ : Law)
variable {K : ℝ} {z : E n} {w : E p}
variable {b : ℝ} {v : E p}


def constant (b K : ℝ) := 4*exp 3 + slack b K

theorem Sizing.slack (s : Sizing n p b K) :
    4*exp 3 ≤ constant b K ∧ slack b K/2 ≤ constant b K ∧ b*K ≤ constant b K := by
  have h := exp_pos 3
  have hb := s.big
  have hk := s.pos
  unfold constant Three.slack
  constructor
  · nlinarith
  · constructor <;> nlinarith

theorem exponent_bound (s : Sizing n p b K) (y : ℝ) :
    decay p y + angularGain θ ϕ b K n y ≤
      3 + exponent 1 (gap θ ϕ) (constant b K) (1/4) n p y := by
  have he := div_le_div_of_nonneg_right s.slack.2.1 (Real.sqrt_nonneg (n:ℝ))
  rw [div_right_comm] at he
  rw [decay,angularGain,dot_gap,exponent]
  linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg y)]

theorem density28 (s : Sizing n p b K) {F : Test n p} (hF : Measurable F)
    {y : ℝ} {c : ℝ≥0∞} (hA : AtAngle r θ ϕ K F y c) :
    angleDensity r θ ϕ K F y ≤
      c * envelope 1 (gap θ ϕ) (constant b K) (1/4) n p y :=
  angular_envelope s.three s.slack.1 y (exponent_bound θ ϕ s y)
    (fun _ _ he => weight_bound r θ ϕ s hF hA he)

structure PairBounds (K b : ℝ) (p : ℕ) : Prop where
  measurable : ∀ F : Test n p, Measurable F → Measurable (angleDensity r θ ϕ K F)
  law : ∀ F : Test n p, Measurable F →
    angleMeasure r θ ϕ K F = volume.withDensity (angleDensity r θ ϕ K F)
  supported : ∀ F : Test n p, Supported p (angleDensity r θ ϕ K F)
  original : ∀ y, angleDensity r θ ϕ K (p := p) 1 y ≤
    envelope 1 (gap θ ϕ) (constant b K) (1/4) n p y
  further : ∀ F : Test n p, Measurable F → ∀ y c, AtAngle r θ ϕ K F y c →
    angleDensity r θ ϕ K F y ≤ c * envelope 1 (gap θ ϕ) (constant b K) (1/4) n p y

theorem pair_bounds (s : Sizing n p b K) : PairBounds r θ ϕ K b p := by
  refine ⟨fun _ hF => mdensity (mproductWeight r θ ϕ K hF),
    fun _ hF => angle_density r θ ϕ (by have := s.three; omega) K hF,
    fun _ _ => density_support _,?_,fun _ hF _ _ hA => density28 r θ ϕ s hF hA⟩
  intro y
  simpa only [one_mul] using density28 r θ ϕ s measurable_one (unit_angle r θ ϕ K y)

structure Guarantee (b η : ℝ) (p : ℕ) : Prop where
  measurable : MeasurableSet {x : E p × E n | Keep r θ (margin η) x.1 x.2}
  probability : ENNReal.ofReal (1-η) ≤ base p n {x | Keep r θ (margin η) x.1 x.2}
  forms : ∀ w : E p, ∀ z, Keep r θ (margin η) w z →
    |‖U w‖^2-1| ≤ constant b (margin η)/√n ∧ FormBounds r θ (margin η) z
  pairs : ∀ ϕ : Law, PairBounds r θ ϕ (margin η) b p

theorem guarantee_of_sizing {η : ℝ} (he : 0 < η) (he' : η < 1)
    (s : Sizing n p b (margin η)) : Guarantee r θ b η p := by
  refine ⟨mkeep r θ measurable_fst measurable_snd _,
    keep_prob r θ he he' s.hn s.hp s.rows s.cols,?_,fun ψ => pair_bounds r θ ψ s⟩
  intro w z hw
  exact ⟨(hw.1.compare s.hn s.hp s.big s.aspect s.pos.le).trans
    (div_le_div_of_nonneg_right s.slack.2.2 (by positivity)),form_bounds r θ s.hn s.rows hw.2⟩

/-- The threshold and constants precede all dimensions, assignments and laws.
The equal-size assignment may be any one fixed by the experiment. -/
theorem lemma28 {η : ℝ} (hb : 1 ≤ b) (he : 0 < η) (he' : η < 1) :
    0 < constant b (margin η) ∧ ∃ N : ℕ,
      ∀ {n p : ℕ}, N ≤ n → Side n p b → ∀ r : Rows n, ∀ θ : Law, Guarantee r θ b η p := by
  have hk := margin_positive he he'
  have hb' : 0 < b := by linarith
  constructor
  · unfold constant slack; positivity
  · obtain ⟨N,hN⟩ := exists_nat_gt (b*(3+(margin η)^2))
    refine ⟨N,?_⟩
    intro n p hn hs r θ
    have h : b*(3+(margin η)^2) ≤ n := hN.le.trans (by exact_mod_cast hn)
    have hp : 3+(margin η)^2 ≤ p := le_of_mul_le_mul_left (h.trans hs.aspect) hb'
    have hn' : 3+(margin η)^2 ≤ n :=
      (le_mul_of_one_le_left (by positivity) hb).trans h
    refine guarantee_of_sizing r θ he he' ⟨hs,hb,?_,hk,?_,?_⟩
    · exact_mod_cast (show (3:ℝ) ≤ p by nlinarith)
    · exact (Real.le_sqrt hk.le (by positivity)).mpr (by linarith)
    · exact (Real.le_sqrt hk.le (by positivity)).mpr (by linarith)

end GraphClustering.Three
end
