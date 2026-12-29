module

public import Loading
public import PressurePoly

/-! Conditional loading bounds for different laws and arbitrary feature strength. -/

@[expose] public section
noncomputable section
open Finset Filter Real GraphClustering.PairCount
open scoped Topology Classical
namespace GraphClustering.Pressure

variable {k : ℕ} {x y ρ b c A : ℝ}
open MeasureTheory
variable {z t q r α : ℝ} {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]


theorem term_step {m j : ℕ} {a : ℝ} (hz : 0 ≤ z) (ht : 0 ≤ t)
    (h : z^2 ≤ 6*t) (hm : 6*((j:ℝ)+1) ≤ ((m:ℝ)+1)*(m+2))
    (he : z^m/m.factorial ≤ a * (t^j/j.factorial)) :
    z^(m+2)/(m+2).factorial ≤ a * (t^(j+1)/(j+1).factorial) := by
  have hh : z^2/(((m:ℝ)+1)*(m+2)) ≤ t/(j+1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hm ht,
      mul_le_mul_of_nonneg_right h (show 0 ≤ (j:ℝ)+1 by positivity)]
  have hx := mul_le_mul he hh (by positivity) ((show 0 ≤ z^m/m.factorial by positivity).trans he)
  convert hx using 1
  · rw [pow_add,Nat.factorial_succ,Nat.factorial_succ]
    push_cast
    field_simp
    ring
  · rw [pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
    field_simp

theorem series_odd (hz : 0 ≤ z) (ht : 0 ≤ t) (h : z^2 ≤ 6*t) :
    sinh z ≤ z * exp t := by
  rw [Real.exp_eq_exp_ℝ]
  refine hasSum_le ?_ (Real.hasSum_sinh z) ((NormedSpace.expSeries_div_hasSum_exp t).mul_left z)
  intro j
  induction j with
  | zero => norm_num
  | succ j ih =>
    rw [show 2*(j+1)+1 = (2*j+1)+2 by omega]
    refine term_step hz ht h ?_ ih
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) j,sq_nonneg (j:ℝ)]

theorem series_even {a : ℝ} (hz : 0 ≤ z) (ht : 0 ≤ t) (h : z^2 ≤ 6*t)
    (he : z^2/2 = a*t) :
    cosh z ≤ 1 + a * (exp t-1) := by
  have hc := (hasSum_nat_add_iff' 1).mpr (Real.hasSum_cosh z)
  have hv := (hasSum_nat_add_iff' 1).mpr (NormedSpace.expSeries_div_hasSum_exp t)
  norm_num [← Real.exp_eq_exp_ℝ] at hc hv
  rw [← sub_le_iff_le_add']
  refine hasSum_le ?_ hc (hv.mul_left a)
  intro j
  induction j with
  | zero => norm_num [Nat.factorial]; exact he.le
  | succ j ih =>
    rw [show 2*(j+1+1) = (2*(j+1))+2 by omega]
    refine term_step hz ht h ?_ ih
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) j,sq_nonneg (j:ℝ)]

def second (μ : Measure ℝ) := ∫ y, y^2 ∂μ
def first (μ : Measure ℝ) := ∫ y, y ∂μ
def supported (μ : Measure ℝ) := ∀ᵐ y ∂μ, y ∈ Set.Icc (0:ℝ) (√2)

theorem cross_kernel (hs : supported μ) (hq : 2/3 ≤ second μ)
    (hb : 0 ≤ b) (hx : 0 ≤ x) :
    loadingA μ b x ≤ exp (b^2*x^2*second μ/2) ∧
    loadingB μ b x ≤ b*x*first μ * exp (b^2*x^2*second μ/2) := by
  let q := second μ
  let t := b^2*x^2*q/2
  have hp : 0 < q := lt_of_lt_of_le (by norm_num) hq
  have ht : 0 ≤ t := by unfold t; positivity
  have hh (y : ℝ) (hy : y ∈ Set.Icc (0:ℝ) (√2)) : (b*x*y)^2 ≤ 6*t := by
    have hu := (pow_le_pow_left₀ hy.1 hy.2 2).trans_eq (Real.sq_sqrt (by norm_num))
    rw [mul_pow,mul_pow]
    unfold t
    have hv : y^2 ≤ 3*q := by unfold q; linarith only [hq,hu]
    linarith only [mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ b^2*x^2)]
  constructor
  · have he : (∫ y, 1 + y^2/q*(exp t-1) ∂μ) = exp t := by
      rw [integral_add (integrable_const _) (loading_integrable hs (by fun_prop)),
        integral_const,probReal_univ,one_smul,integral_mul_const,integral_div]
      change 1 + q/q*(exp t-1) = _
      rw [div_self hp.ne',one_mul]; ring
    refine le_trans ?_ he.le
    refine integral_mono_ae (loading_integrable hs (by fun_prop))
      (loading_integrable hs (by fun_prop)) ?_
    filter_upwards [hs] with y hy
    exact series_even (mul_nonneg (mul_nonneg hb hx) hy.1) ht (hh y hy)
      (by unfold t; field_simp)
  · have he : (∫ y, b*x*y*exp t ∂μ) = b*x*first μ * exp t := by
      rw [integral_mul_const,integral_const_mul,first]
    refine le_trans ?_ he.le
    refine integral_mono_ae (loading_integrable hs (by fun_prop))
      (loading_integrable hs (by fun_prop)) ?_
    filter_upwards [hs] with y hy
    exact series_odd (mul_nonneg (mul_nonneg hb hx) hy.1) ht (hh y hy)

end GraphClustering.Pressure
end
