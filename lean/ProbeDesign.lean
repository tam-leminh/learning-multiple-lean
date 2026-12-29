module

public import ProbeShort

/-! Observable short tests with a dimension-independent block coefficient. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real InnerProductSpace ContinuousLinearMap
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Probe

variable {n p i : ℕ}
variable {b B r : ℝ} {H : Op n} {a : Spike n p}


structure Design (b B : ℝ) where
  tune : Tuning b (1/16)
  pos : 0 < B
  span : ℝ
  spos : 0 < span
  steps : span ≤ tune.β
  safety : 9*span ≤ tune.κ
  drift : (3*B+4)*span ≤ 1/4

theorem design_exists (c : Tuning b (1/16)) (hp : 0 < B) :
    ∃ t : Design b B, t.tune = c := by
  have hx := c.bpos
  have hy := c.kpos
  let a := min c.β (min (c.κ/9) ((1/4)/(3*B+4)))
  have h1 : 9*a ≤ c.κ := by linarith [show a ≤ c.κ/9 from
    (min_le_right _ _).trans (min_le_left _ _)]
  have h2 : (3*B+4)*a ≤ 1/4 :=
    (le_div_iff₀' (by positivity : 0 < 3*B+4)).mp
      ((min_le_right _ _).trans (min_le_right _ _))
  exact ⟨⟨c,hp,a,by unfold a; positivity,min_le_left _ _,h1,h2⟩,rfl⟩

variable (t : Design b B)

def Design.topScale := min t.tune.r₀ (t.span/2)
def Design.stepsAt (r : ℝ) := ⌊t.span/r⌋₊

theorem Design.top_pos : 0 < t.topScale :=
  lt_min t.tune.rpos (half_pos t.spos)

structure Window (n : ℕ) (r : ℝ) : Prop where
  pos : 0 < r
  top : r ≤ t.topScale
  enough : 1 ≤ n*r^3

theorem root_window (hn : 0 < n) (hr : (n:ℝ)^(-(1/3:ℝ)) ≤ r) (ht : r ≤ t.topScale) :
    Window t n r := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hr' : 0 < (n:ℝ)^(-(1/3:ℝ)) := by positivity
  refine ⟨hr'.trans_le hr,ht,?_⟩
  have he : ((n:ℝ)^(-(1/3:ℝ)))^3 = (n:ℝ)⁻¹ := by
    rw [← Real.rpow_mul_natCast hn'.le]
    norm_num [Real.rpow_neg_one]
  exact (mul_inv_cancel₀ hn'.ne').symm.le.trans (mul_le_mul_of_nonneg_left
    (he ▸ pow_le_pow_left₀ hr'.le hr 3) hn'.le)

def Design.reject (r : ℝ) (H : Op n) (e : E p) (M : Rect n p) :=
  t.stepsAt r * r^2 / 16 < statistic (clip r t.tune.D H) (range (t.stepsAt r)) e M

theorem Design.observable {Ω : Type} [MeasurableSpace Ω] {K : Ω → Op n}
    {M : Ω → Rect n p} {e : Ω → E p} (hK : Measurable K) (he : Measurable e)
    (hM : Measurable M) (r : ℝ) : MeasurableSet {z | t.reject r (K z) (e z) (M z)} :=
  measurableSet_lt measurable_const
    (mstatistic ((mclip r t.tune.D).comp hK) he hM (range (t.stepsAt r)))

variable {t : Design b B} (w : Window t n r)

theorem Window.small (w : Window t n r) : r ≤ t.tune.r₀ := w.top.trans (min_le_left _ _)

theorem Window.block (w : Window t n r) :
    0 < t.stepsAt r ∧ t.span/2 ≤ t.stepsAt r * r ∧ t.stepsAt r * r ≤ t.span := by
  have hr := w.pos
  have ha := t.spos
  have h : r ≤ t.span/2 := w.top.trans (min_le_right _ _)
  have hh := (div_lt_iff₀ hr).mp (Nat.lt_floor_add_one (t.span/r))
  unfold Design.stepsAt
  exact ⟨Nat.floor_pos.mpr ((le_div_iff₀ hr).mpr (by linarith)),by linarith,
    (le_div_iff₀ hr).mp (Nat.floor_le (by positivity))⟩

theorem Window.scale (w : Window t n r) : Scale t.tune n (t.stepsAt r) r 1 := by
  obtain ⟨h0,_,h1⟩ := w.block
  refine ⟨w.pos,w.small,h0,?_,zero_lt_one,le_rfl,?_⟩
  · apply le_of_mul_le_mul_right _ w.pos
    refine (h1.trans t.steps).trans ?_
    nlinarith only [mul_le_mul_of_nonneg_left w.enough t.tune.bpos.le]
  · linarith [t.safety,t.spos]

theorem Window.atMost (w : Window t n r) :
    t.stepsAt r * r ≤ 1 ∧ (t.stepsAt r : ℝ) ≤ n*r^2 := by
  have h : t.stepsAt r * r ≤ 1 := w.block.2.2.trans (by linarith [t.safety,t.tune.klt])
  exact ⟨h,le_of_mul_le_mul_right (by nlinarith only [h,w.enough]) w.pos⟩

theorem Window.short (w : Window t n r) (h : Inputs a H b t.tune.ω r)
    (hs : |a.rate H - 1| ≤ B*r) : Short (regime h w.scale) B := by
  refine ⟨t.pos,hs,?_,?_⟩
  · change 9*t.stepsAt r*r ≤ t.tune.κ
    linarith [t.safety,w.block.2.2]
  · change (3*B+4)*t.stepsAt r*r ≤ 1/4
    have := t.pos
    linarith [t.drift,mul_le_mul_of_nonneg_left w.block.2.2
      (by positivity : 0 ≤ 3*B+4)]

end GraphClustering.Probe
end
