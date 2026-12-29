module

public import ReplicateMaximum

/-! Gaussian integration of the angular envelope when the quadratic coefficient is negative. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Probe GraphClustering.Angular
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Replicate

variable {m n p : ℕ}
variable {l Δ C c b q r R u d : ℝ}

def quadratic (l Δ C c : ℝ) (n : ℕ) := (l-1)/2 + C/√n - c*Δ^2

theorem menvelope (l Δ C c : ℝ) (n p : ℕ) : Measurable (envelope l Δ C c n p) := by
  have he : Continuous (exponent l Δ C c n p) := by unfold exponent; fun_prop
  exact measurable_const.mul ((mex he.measurable).add measurable_const)

theorem env_upper {y z : ℝ} (hC : 0 ≤ C)
    (h : exponent l Δ C c n p y ≤ z) (h' : -c*n ≤ z) :
    envelope l Δ C c n p y ≤ ENNReal.ofReal (2*C) * ex z := by
  unfold envelope
  refine le_trans (mul_le_mul_right (add_le_add (ex_mono h) (ex_mono h')) _) ?_
  rw [← two_mul,mul_comm (2:ℝ) C,ENNReal.ofReal_mul hC,ENNReal.ofReal_ofNat,mul_assoc]

theorem exponent_le {y : ℝ} : exponent l Δ C c n p y ≤ quadratic l Δ C c n*y^2 :=
  sub_le_self _ (by positivity)

theorem gaussian_int (hr : 0 < r) (hq : 0 < q) :
    (∫⁻ y : ℝ, ex (-(r*q^2)*y^2)) = ENNReal.ofReal (√(π/r)/q) := by
  unfold ex
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_mul_sq
    (show 0 < r*q^2 by positivity)) (Eventually.of_forall fun _ => (exp_pos _).le),
    integral_gaussian,← div_div,Real.sqrt_div' _ (sq_nonneg q),Real.sqrt_sq hq.le]

def gaussConst (C r : ℝ) := 2*C*√(π/r)

theorem gaussConst_pos (hC : 0 < C) (hr : 0 < r) : 0 < gaussConst C r := by
  unfold gaussConst
  positivity

theorem axis_bound (hC : 0 ≤ C) (hr : 0 < r) (hq : 0 < q) (hu : q ≤ 1)
    (hc : r*p ≤ c*n) (h : quadratic l Δ C c n ≤ -(r*q^2)) :
    (∫⁻ y, envelope l Δ C c n p y ∂axis p) ≤ ENNReal.ofReal (gaussConst C r / q) := by
  let f (y : ℝ) := ENNReal.ofReal (2*C) * ex (-(r*q^2)*y^2)
  refine le_trans (b := ∫⁻ y, f y ∂axis p) (lintegral_mono_ae ?_) ?_
  · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with y hy
    refine env_upper hC (exponent_le.trans (mul_le_mul_of_nonneg_right h (sq_nonneg _))) ?_
    have hy' := pow_le_pow_left₀ hy.1 hy.2 2
    rw [Real.sq_sqrt (by positivity)] at hy'
    have hh : q^2 ≤ 1 := by nlinarith
    rw [neg_mul,neg_mul,neg_le_neg_iff]
    refine le_trans ?_ hc
    exact (mul_le_mul (mul_le_of_le_one_right hr.le hh) hy' (sq_nonneg _) hr.le)
  refine (setLIntegral_le_lintegral _ f).trans ?_
  rw [show f = (fun y : ℝ => ENNReal.ofReal (2*C) * ex (-(r*q^2)*y^2)) from rfl,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,gaussian_int hr hq,
    ← ENNReal.ofReal_mul (by positivity),gaussConst,mul_div_assoc]


variable {G X : Type} [MeasurableSpace X]
variable {Ω : Type} [MeasurableSpace Ω]
variable {P Q : Model G X n p} {g : Fin m → G}
variable {f k : Cut G X m n p}
variable [MeasurableSpace G] [Fintype G] [MeasurableSingletonClass G]
variable {μ : Measure G} [IsProbabilityMeasure μ]

theorem negative (s : Single μ P Q l Δ C c) (hf : Good f) (hk : Good k)
    {v : ℝ≥0∞} (hb : Barrier P Q f k (fun _ => v))
    (hC : 0 ≤ C) (hr : 0 < r) (hq : 0 < q) (hu : q ≤ 1)
    (hc : r*p ≤ c*n) (h : quadratic l Δ C c n ≤ -(r*q^2)) :
    I μ P Q f k ≤ ENNReal.ofReal ((gaussConst C r / q)^m) * v := by
  have hm := menvelope l Δ C c n p
  have ht : Measurable (fun y : Fin m → ℝ => ∏ i, envelope l Δ C c n p (y i)) :=
    measurable_fun_prod _ fun i _ => hm.comp (measurable_pi_apply i)
  refine (joint s hf hk measurable_const hb).trans ?_
  rw [lintegral_mul_const v ht,iid,pi_int _ (f := fun _ => envelope l Δ C c n p)
    (fun _ => hm),prod_const,card_univ,Fintype.card_fin,
    ENNReal.ofReal_pow (by unfold gaussConst; positivity)]
  exact mul_le_mul_left (pow_le_pow_left (axis_bound hC hr hq hu hc h) m) _


end GraphClustering.Replicate
end
