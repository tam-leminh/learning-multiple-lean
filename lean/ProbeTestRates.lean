module

public import ProbeDesign

/-! An explicit common exponential rate for the two errors in (101). -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real InnerProductSpace ContinuousLinearMap
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Probe

variable {n p i : ℕ}
variable {b B r : ℝ} {H : Op n} {a : Spike n p}
variable (t : Design b B)


def Design.fast := probRate (cap b) t.tune.D t.tune.ε t.tune.κ
def Design.rate := min (t.fast/2) (min (1/(64 * varCap (cap b)))
  (energyRate (cap b) (1/32) * t.span/2))
def Design.prefactor := 24 * t.rate⁻¹ + 6
def Design.decay (n : ℕ) (r : ℝ) := ex (-t.rate*n*r^3)
def Design.total (n : ℕ) (r : ℝ) := ENNReal.ofReal t.prefactor * t.decay n r

theorem Design.rate_pos : 0 < t.rate := by
  have hl := t.tune.cpos
  have hp : 0 < t.fast := probRate_pos hl t.tune.dpos t.tune.epos t.tune.kpos
  have he := energy_pos hl (by norm_num : (0:ℝ) < 1/32)
  have ha := t.spos
  unfold Design.rate varCap
  positivity

theorem Design.prefactor_pos : 0 < t.prefactor := by
  have := t.rate_pos
  unfold Design.prefactor
  positivity

theorem Design.total_eq (n : ℕ) (r : ℝ) :
    t.total n r = (24*ENNReal.ofReal t.rate⁻¹ + 6)*t.decay n r := by
  have := t.rate_pos
  rw [Design.total,Design.prefactor,ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat,ENNReal.ofReal_ofNat]

theorem ex_absorb {m : ℕ} {x y c : ℝ} (hc : 0 < c) (hm : (m:ℝ) ≤ x) :
    (m:ℝ≥0∞) * ex y ≤ ENNReal.ofReal c⁻¹ * ex (c*x+y) := by
  have hu : (m:ℝ) ≤ c⁻¹ * Real.exp (c*x) := by
    rw [← div_eq_inv_mul,le_div_iff₀ hc]
    linarith [Real.add_one_le_exp (c*x),mul_le_mul_of_nonneg_left hm hc.le]
  have h := ENNReal.ofReal_le_ofReal hu
  rw [ENNReal.ofReal_natCast,ENNReal.ofReal_mul (by positivity)] at h
  rw [ex_mul,← mul_assoc]
  exact mul_le_mul_left h _

variable {t : Design b B}

theorem Window.charge_bound (w : Window t n r) :
    probCost t.fast r 1 n (t.stepsAt r) ≤ 12*ENNReal.ofReal t.rate⁻¹ * t.decay n r := by
  have hc := t.rate_pos
  have hf : t.rate ≤ t.fast/2 := min_le_left _ _
  have hr := w.pos
  have hr' := w.small.trans t.tune.rsmall
  rw [probCost,Design.decay,mul_assoc 12,mul_assoc 12]
  refine mul_le_mul_right ((ex_absorb hc w.atMost.2).trans (mul_le_mul_right (ex_mono ?_) _)) _
  have hh : t.rate*r ≤ t.fast-t.rate := by
    linarith [mul_le_of_le_one_right hc.le hr']
  nlinarith only [mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (n:ℝ)*r^2)]

theorem Window.noise_bound (w : Window t n r) :
    ex (-(n:ℝ)*(r/4)^2 / (4*t.stepsAt r*varCap (cap b))) ≤ t.decay n r := by
  have hl := t.tune.cpos
  have hm := w.block.1
  have hv : 0 < varCap (cap b) := by unfold varCap; positivity
  have hc : t.rate ≤ 1/(64*varCap (cap b)) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hc' := (le_div_iff₀ (by positivity : 0 < 64*varCap (cap b))).mp hc
  have hh := mul_le_mul hc' w.atMost.1 (mul_nonneg (by positivity) w.pos.le)
    (by norm_num)
  apply ex_mono
  rw [div_le_iff₀ (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (n:ℝ)*r^2)]

theorem Window.energy_bound (w : Window t n r) :
    ex (-energyRate (cap b) (1/32)*n*(t.stepsAt r)*r^4) ≤ t.decay n r := by
  have hc : t.rate ≤ energyRate (cap b) (1/32)*t.span/2 :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hh : t.rate ≤ energyRate (cap b) (1/32)*(t.stepsAt r*r) := by
    have he := energy_pos t.tune.cpos (by norm_num : (0:ℝ) < 1/32)
    linarith [mul_le_mul_of_nonneg_left w.block.2.1 he.le]
  have hr := w.pos
  apply ex_mono
  nlinarith only [mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (n:ℝ)*r^3)]

end GraphClustering.Probe
end
