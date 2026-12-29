module

public import ReplicateHorizon

/-! Test-scale lower bound independent of the retention tolerance and the excess parameter. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Probe GraphClustering.Angular
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Replicate

variable {m n p : ℕ}
variable {l A C E D b B c c₀ e T W : ℝ} {levels : ℕ → ℝ}
variable {t : Design b B}

structure LargeA (t : Design b B) (m : ℕ) (A : ℝ) : Prop where
  one : 1 ≤ A
  first : m*b ≤ t.rate*A/16
  third : (m:ℝ)+3 ≤ t.rate*A^3/16

theorem large_A (t : Design b B) (m : ℕ) : ∀ᶠ A in atTop, LargeA t m A := by
  have h1 := (tendsto_id.const_mul_atTop t.rate_pos).atTop_div_const
    (by norm_num : (0:ℝ) < 16)
  have h3 := ((tendsto_pow_atTop (by decide : 3 ≠ 0)).const_mul_atTop t.rate_pos).atTop_div_const
    (by norm_num : (0:ℝ) < 16)
  filter_upwards [eventually_ge_atTop 1,h1.eventually (eventually_ge_atTop (m*b)),
    h3.eventually (eventually_ge_atTop ((m:ℝ)+3))] with A ha h h'
  exact ⟨ha,h,h'⟩

theorem LargeA.reserve (h : LargeA t m A) (hn : 0 < n) :
    Replicate.reserve m n ≤ t.rate*n*(testScale A n)^3/16 ∧
      Replicate.reserve 1 n ≤ t.rate*n*(testScale A n)^3 := by
  have hl := log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)
  have hh := mul_le_mul_of_nonneg_right h.third hl
  have hm := mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hl
  rw [mul_assoc t.rate,test_cube hn]
  unfold Replicate.reserve
  rw [Nat.cast_one]
  constructor <;> linarith only [hh,hl,hm]

def testCost (t : Design b B) (m : ℕ) := m * t.prefactor

theorem null_rate (h : LargeA t m A) (hn : 0 < n) :
    (m:ℝ≥0∞) * n * t.total n (testScale A n) ≤
      ENNReal.ofReal (testCost t m * ((n:ℝ)^2)⁻¹) := by
  have ht := t.prefactor_pos
  rw [Design.total,Design.decay,ex,← ENNReal.ofReal_mul ht.le,
    ← ENNReal.ofReal_natCast,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ m*(n:ℝ)*(t.prefactor*exp (-reserve 1 n)) := by
      gcongr
      linarith only [(h.reserve hn).2]
    _ = testCost t m * ((n:ℝ)^2)⁻¹ := by
      rw [← reserve_eq 1 hn,pow_one,testCost]
      ring

theorem test_failure (h : LargeA t m A) (ht : TestGuarantee t)
    (hs : Side n p b) (hl : 1 ≤ log n)
    {H : Fin m → Op n} {w : Fin m → Probe.E p} (hH : ∀ i, WeightOK (H i)) (hw : ∀ i, w i ≠ 0) :
    standard m n p {Z | ¬Clear t (testScale A n) H w Z} ≤
      ENNReal.ofReal (testCost t m * ((n:ℝ)^2)⁻¹) :=
  (clear_fail ht hs hH hw (test_lower h.one hl)).trans (null_rate h hs.hn)

theorem direction_small (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C/√n ≤ 1/4 * Path.scale n := by
  have ht := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/6)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul C
  rw [mul_zero] at ht
  filter_upwards [eventually_gt_atTop 0,ht.eventually_le_const (by norm_num : (0:ℝ) < 1/4)]
    with n hn hh
  have he : C/√n = C*(n:ℝ)^(-(1/6:ℝ))*Path.scale n := by
    rw [Real.sqrt_eq_rpow,div_eq_mul_inv C,← Real.rpow_neg (by positivity),Path.scale,
      mul_assoc,← Real.rpow_add (by positivity)]
    norm_num
  rw [he]
  exact mul_le_mul_of_nonneg_right hh (scale_pos hn).le

theorem error_small (E : ℝ) : ∀ᶠ n : ℕ in atTop, E*Path.scale n ≤ rho n := by
  filter_upwards [eventually_gt_atTop 0,
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp log_inf).eventually
      (eventually_ge_atTop E)] with n hn he
  exact mul_le_mul_of_nonneg_right he (scale_pos hn).le

theorem outer_event (hl : Critical levels c₀) (hc : 0 < c₀) (hc' : c₀ ≤ 1)
    (hC : 0 < C) (hd : 0 < c) :
    ∀ᶠ n in atTop, gain (levels n) C n ≤ c/2 * spacing (last (levels n) n)^2 := by
  filter_upwards [positive_excess hl hc hc',log_inf.eventually (eventually_ge_atTop 1),
    (small_at_last hl.1 (C+1)).eventually_le_const (by positivity : 0 < c/2),
    eventually_gt_atTop 0] with n hu hlog hh hn
  have he := excess_budget hlog (e := C/√n)
    (by rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left (scale_floor hn) hC.le)
    hC.le le_rfl hu
  have h1 : gain (levels n) C n ≤ (C+1) * log n * Path.scale n := by
    unfold gain
    linarith only [he,le_max_left (levels n-1) 0,le_max_right (levels n-1) 0]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (4:ℝ)^last (levels n) n)
  rw [mul_left_comm _ (c/2),spacing_sq,mul_one]
  exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans hh

theorem clock_sq (hn : 0 < n) (l : ℝ) : exp (-clock l n)^2 = floorGap l n := by
  rw [← exp_natCast_mul,← clock_id hn]
  congr 1
  push_cast
  ring

theorem below_phase (hn : 0 < n) (hl : Path.scale n ≤ 1-l)
    (hC : C/√n ≤ 1/4 * Path.scale n) (b c : ℝ) :
    gain l C n ≤ -(decayRate b c * exp (-clock l n)^2) := by
  have he : floorGap l n = 1-l := by
    rw [floorGap,max_eq_left ((scale_pos hn).le.trans hl),max_eq_left hl]
  have hr := mul_le_mul_of_nonneg_right
    (show decayRate b c ≤ 1/4 from min_le_right _ _) ((scale_pos hn).le.trans hl)
  rw [clock_sq hn,he,gain]
  linarith


end GraphClustering.Replicate
end
