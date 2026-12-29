module

public import TrialParameters

/-! The horizon, block geometry and variance budget imply the uniform two-regime guarantee. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.TrialSearch
open GraphClustering.Probe

variable {n p i : ℕ}

variable {B r : ℝ} {a : Config B} {x : Spike n p} {H : Op n}

theorem Window.calibrated (h : Window a n r) (hi : Inputs x H B a.t.ω r) :
    Calibrated (regime hi h.scaled) a.b := by
  have hb := a.hb
  have hr := h.pos
  obtain ⟨hw,hw',_⟩ := width_bounds hr (h.small.trans (min_le_right _ _))
  refine ⟨hb,a.small,a.budget,?_,?_,?_,h.tol.2.1,hw,hw'⟩
  · change 6*varCap (cap B) ≤ a.b^2*((n:ℝ)*r^3)/1000
    have hu : 6000*varCap (cap B)/a.b^2 ≤ n*r^3 :=
      (le_max_left _ _).trans ((le_max_right _ _).trans h.large)
    rw [div_le_iff₀ (by positivity)] at hu
    linarith
  · change 3*varCap (cap B)*r*steps a.params n r ≤ a.t.κ*((n:ℝ)*r^3)/16
    have hv : 0 < varCap (cap B) := by have := a.t.cpos; unfold varCap; positivity
    linarith only [mul_le_mul_of_nonneg_right a.loss (show 0 ≤ (n:ℝ)*r^3 by positivity),
      mul_le_mul_of_nonneg_left h.bounds.2.2 (show 0 ≤ 3*varCap (cap B)*r by positivity)]
  · change 2*a.b^2*((n:ℝ)*r^3) ≤ lowerVar B/2*r*steps a.params n r
    have hv : 0 < lowerVar B := by have := a.t.cpos; unfold lowerVar; positivity
    linarith only [mul_le_mul_of_nonneg_right a.growth (show 0 ≤ (n:ℝ)*r^3 by positivity),
      mul_le_mul_of_nonneg_left h.bounds.2.1 (show 0 ≤ lowerVar B/2*r by positivity)]

theorem Window.rates (h : Window a n r) (hi : Inputs x H B a.t.ω r) :
    Rates (regime hi h.scaled) a.b a.ψ a.c := by
  have hb := a.hb
  have hr := h.pos
  have hc := a.hc
  have hB : 0 < B := by linarith [a.t.big]
  have hr' : r ≤ 1 := by linarith [h.small.trans (min_le_right _ _)]
  have hm := h.tol.2.2
  refine ⟨h.calibrated hi,?_,a.hψ,a.smallψ,a.slope,a.noise,?_,a.energy,?_,?_,
    (width_bounds hr (h.small.trans (min_le_right _ _))).2.2⟩
  · rw [offset,mul_pow,factor_sq]
    change n*r*(a.tolerance n r*r)^2 ≤ lowerVar B
    linarith only [hm,a.hu₁]
  · change a.c*((n:ℝ)*r^3) ≤ probRate (cap B) a.t.D a.t.ε a.t.κ*n*(a.tolerance n r)^2*r^2
    apply le_of_mul_le_mul_right _ hr
    linarith only [mul_le_mul_of_nonneg_left h.upper hc.le,a.charge,
      congrArg (fun z => probRate (cap B) a.t.D a.t.ε a.t.κ*z) hm]
  · change a.c*((n:ℝ)*r^3) ≤ p/64
    have h₁ := (le_div_iff₀ (show 0 < 64*B by positivity)).mp a.radial
    have h₂ := mul_le_mul_of_nonneg_right hi.aspect hc.le
    have h₃ := mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg p)
    have h₄ := mul_le_mul_of_nonneg_left (pow_le_one₀ hr.le hr' (n := 3))
      (show 0 ≤ a.c*n by positivity)
    linarith only [h₂,h₃,h₄]
  · change a.c*((n:ℝ)*r^3) ≤ p*a.b^2*r^2/6400
    have h₁ := (le_div_iff₀ (show 0 < 6400*B by positivity)).mp a.linear
    have h₂ := mul_le_mul_of_nonneg_right hi.aspect (show 0 ≤ a.c*r^2 by positivity)
    have h₃ := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ p*r^2 by positivity)
    have h₄ := mul_le_mul_of_nonneg_left hr' (show 0 ≤ a.c*n*r^2 by positivity)
    linarith only [h₂,h₃,h₄]

theorem config_good (a : Config B) :
    GoodTrial B a.params 20 a.c (min a.t.r₀ (1/20)) a.threshold := by
  refine ⟨a.t.dpos,a.hβ,a.hβ₁,a.hb,?_⟩
  intro n p r x H hr hs hl hu hi
  have h : Window a n r := ⟨hr,hs,hl,hu⟩
  have hin : Inputs x H B a.t.ω r :=
    { hi with second := hi.second.trans (by rw [zero_mul]; exact mul_nonneg a.t.opos.le hr.le) }
  exact fixed_bound (h.rates hin) (signal26 hin h.scaled _)

/-- Appendix M, Steps 4–6. One pair of design constants and one clipping
parameter work uniformly for both coefficient ranges and all dimensions. -/
theorem noisy_trial (hB : 2 ≤ B) :
    ∃ (t : Params) (c r₀ R₀ : ℝ), 0 < c ∧ 0 < r₀ ∧ GoodTrial B t 20 c r₀ R₀ := by
  obtain ⟨a⟩ := config_exists hB
  exact ⟨a.params,a.c,_,_,a.hc,lt_min a.t.rpos (by norm_num),config_good a⟩

end GraphClustering.TrialSearch
end
