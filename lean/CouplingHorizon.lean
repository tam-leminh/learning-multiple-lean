module

public import CouplingJoint
public import Horizon

/-! General cutoff and logarithmic slack for every positive coefficient in (68). -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Cycle
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Coupling

variable {P t v C L D α u η q R : ℝ} {n M : ℕ} {T : ℕ → ℝ}


def quarter (t : ℝ) := t^(1/4:ℝ)
def eighth (t : ℝ) := t^(1/8:ℝ)
def reserve (P t : ℝ) := P*quarter t
def horizon (P t : ℝ) := ⌊(t-reserve P t)/log 2⌋₊
def cutoff (P t : ℝ) := 4 ^ horizon P t

theorem horizon_one (t : ℝ) : horizon 1 t = boundaryHorizon t := by
  simp [horizon,reserve,quarter,boundaryHorizon]

theorem power_bound (C : ℝ) {a b : ℝ} (h : a < b) :
    ∀ᶠ x : ℝ in atTop, C*x^a ≤ x^b := by
  filter_upwards [(tendsto_rpow_atTop (sub_pos.mpr h)).eventually (eventually_ge_atTop C),
    eventually_gt_atTop 0] with x hx hx'
  calc
    _ ≤ x^(b-a) * x^a := mul_le_mul_of_nonneg_right hx (by positivity)
    _ = _ := by rw [← rpow_add hx',sub_add_cancel]

theorem reserve_inf (hP : 0 < P) : Tendsto (reserve P) atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).const_mul_atTop hP

theorem reserve_small (P : ℝ) : ∀ᶠ t in atTop, reserve P t ≤ t := by
  simpa only [reserve,quarter,rpow_one] using power_bound P (by norm_num : (1:ℝ)/4 < 1)

theorem horizon_le (h : reserve P t ≤ t) : (horizon P t : ℝ) * log 2 ≤ t - reserve P t :=
  (le_div_iff₀ (log_pos (by norm_num : (1:ℝ) < 2))).mp
    (Nat.floor_le (div_nonneg (sub_nonneg.mpr h) (by positivity)))

theorem cutoff_exp (P t : ℝ) :
    (cutoff P t : ℝ) = exp ((horizon P t:ℝ)*(2 * log 2)) := by
  rw [cutoff,Nat.cast_pow,Nat.cast_ofNat,show 2*log 2 = log 4 by
    rw [show (4:ℝ) = 2^2 by norm_num,log_pow,Nat.cast_ofNat],
    exp_natCast_mul,exp_log (by norm_num)]

theorem quarter_bound (ht : 0 ≤ t) (hv : 0 ≤ v) (h : v ≤ 12*t) :
    quarter v ≤ 2 * quarter t := by
  have he : (16:ℝ)^(1/4:ℝ) = 2 := by
    rw [show (16:ℝ) = 2^4 by norm_num,← rpow_natCast_mul (by norm_num)]
    norm_num
  calc
    _ ≤ (16*t)^(1/4:ℝ) := rpow_le_rpow hv (by linarith) (by norm_num)
    _ = _ := by rw [mul_rpow (by norm_num) ht,he,quarter]

theorem log_allowance (hP : 0 < P) (D : ℝ) :
    ∀ᶠ v : ℝ in atTop, D*log v ≤ reserve P v / 4 := by
  have hh := ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).const_mul_left D).bound
    (show 0 < P/4 by positivity)
  filter_upwards [hh,eventually_gt_atTop 0] with v hv hv'
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < v^(1/4:ℝ))] at hv
  exact (le_abs_self _).trans (hv.trans_eq (by unfold reserve quarter; ring))

theorem reserve_margin (hP : 0 < P) (ht : 0 ≤ t) (hv : 0 ≤ v)
    (h : t ≤ v/6) (hs : reserve P v ≤ v/2) :
    2*t - v/3 + reserve P v/4 ≤ reserve P t/2 := by
  rcases le_total v (12*t) with hh|hh
  · have hb := mul_le_mul_of_nonneg_left (quarter_bound ht hv hh) hP.le
    unfold reserve
    linarith
  have : 0 ≤ reserve P t := by unfold reserve quarter; positivity
  linarith

theorem log_inf : Tendsto (fun n : ℕ => log n) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem small_half (P : ℝ) : ∀ᶠ v in atTop, reserve P v ≤ v/2 := by
  filter_upwards [reserve_small (2*P)] with v hv
  unfold reserve at *
  linarith

theorem cutoff_decay (hP : 0 < P) (hT : Tendsto T atTop atTop)
    (h : ∀ᶠ n in atTop, T n ≤ log n/6) (D : ℝ) :
    ∀ᶠ n in atTop, (cutoff P (T n):ℝ) * (n:ℝ)^(-(1:ℝ)/3) * (log n)^D ≤
      exp (-(3/2)*reserve P (T n)) := by
  filter_upwards [hT.eventually (reserve_small P),hT.eventually (eventually_ge_atTop 0),
    log_inf.eventually (log_allowance hP D),log_inf.eventually (small_half P),
    log_inf.eventually (eventually_gt_atTop 0),h,eventually_gt_atTop 0] with n hs ht hd hv hl hu hn
  have ha := reserve_margin hP ht hl.le hu hv
  have hj := horizon_le hs
  rw [cutoff_exp,rpow_def_of_pos (by positivity : 0 < (n:ℝ)),rpow_def_of_pos hl,
    ← exp_add,← exp_add,exp_le_exp]
  linarith only [hj,ha,hd]

end GraphClustering.Coupling
end
