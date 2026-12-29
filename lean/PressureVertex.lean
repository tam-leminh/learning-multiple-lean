module

public import PressureSelf
public import PressureAverage

/-! Average a pair of signs and the second loading at a vertex. -/

@[expose] public section
noncomputable section
open Finset Filter Real GraphClustering.PairCount
open scoped Topology Classical
namespace GraphClustering.Pressure

variable {k : ℕ} {x y ρ b c A : ℝ}
open MeasureTheory
variable {z t q r α : ℝ} {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]


def signed (k : ℕ) (x b z t : ℝ) :=
  ((1+x)^k*exp (b*z*t)+(1-x)^k*exp (-(b*z*t)))/2

def site (ν : Measure ℝ) (k : ℕ) (x b z : ℝ) :=
  ∫ y, signed k x b z y ∂ν

def ratio (k : ℕ) (x : ℝ) := oddP k x / evenP k x

theorem signed_nonneg (k : ℕ) (hx : |x| ≤ 1) (b z t : ℝ) : 0 ≤ signed k x b z t := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hx
  have h : 0 ≤ 1+x := by linarith
  have h' := sub_nonneg.mpr h₂
  unfold signed
  positivity

theorem signed_abs (k : ℕ) (x b : ℝ) (hz : 0 ≤ z) (ht : 0 ≤ t) :
    signed k x b z t ≤ signed k |x| |b| z t := by
  have hh (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) :
      signed k (-r) s z t ≤ signed k r s z t := by
    have he : exp (-(s*z*t)) ≤ exp (s*z*t) := exp_le_exp.mpr (neg_le_self (by positivity))
    have hp := (poly_nonneg k hr).2.1
    unfold oddP at hp
    unfold signed
    rw [sub_neg_eq_add,← sub_eq_add_neg]
    linarith only [mul_nonneg hp (sub_nonneg.mpr he)]
  have hv (r s : ℝ) : signed k r (-s) z t = signed k (-r) s z t := by
    unfold signed
    rw [neg_mul,neg_mul,neg_neg,sub_neg_eq_add,← sub_eq_add_neg,add_comm]
  rcases le_total 0 b with hb | hb
  · rw [abs_of_nonneg hb]
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_nonpos hx]
      simpa using hh (-x) b (neg_nonneg.mpr hx) hb
  · rw [abs_of_nonpos hb,show signed k x b z t = signed k (-x) (-b) z t by
      simpa using hv x (-b)]
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
      exact hh _ _ hx (neg_nonneg.mpr hb)
    · rw [abs_of_nonpos hx]

theorem site_abs (hs : supported ν) (k : ℕ) (x b : ℝ) (hz : 0 ≤ z) :
    site ν k x b z ≤ site ν k |x| |b| z := by
  refine integral_mono_ae (loading_integrable hs (by unfold signed; fun_prop))
    (loading_integrable hs (by unfold signed; fun_prop)) ?_
  filter_upwards [hs] with t ht
  exact signed_abs k x b hz ht.1

theorem ratio_bounds (k : ℕ) (hx : 0 ≤ x) : 0 ≤ ratio k x ∧ ratio k x ≤ k*x := by
  obtain ⟨h₁,h₂,h₃⟩ := poly_nonneg k hx
  have h := zero_lt_one.trans_le h₁
  exact ⟨div_nonneg h₂ h.le,(div_le_iff₀ h).mpr h₃⟩

theorem site_eq (hs : supported ν) (k : ℕ) (hx : 0 ≤ x) (b z : ℝ) :
    site ν k x b z = evenP k x * kernel ν (ratio k x) b z := by
  have h := zero_lt_one.trans_le (poly_nonneg k hx).1
  rw [site,kernel,ratio,mul_add,← mul_assoc, mul_div_cancel₀ _ h.ne',loadingA,loadingB,
    ← integral_const_mul,← integral_const_mul,
    ← integral_add (loading_integrable hs (by fun_prop)) (loading_integrable hs (by fun_prop))]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [signed,Real.cosh_eq,Real.sinh_eq,evenP,oddP]
  ring

theorem poly_split (k : ℕ) (hx : 0 ≤ x) (b c : ℝ) :
    poly k x (b*c) = evenP k x * (1+ratio k x*b*c) := by
  have h := zero_lt_one.trans_le (poly_nonneg k hx).1
  rw [poly,ratio]
  field_simp

theorem site_bound {γ : ℝ} {a : Coeff} (hs : supported ν) (hm : supported μ) (k : ℕ)
    (hx : 0 ≤ x) (hb : 0 ≤ b) (hz : z ∈ Set.Icc (0:ℝ) (√2))
    (h : LoadBound μ ν (ratio k x) b γ a) :
    log (site ν k x b z) ≤ log (poly k x (b*(first μ*first ν))) +
      b^2*second μ*second ν/2-γ*(second μ-1)+a.error μ z := by
  have hu := zero_lt_one.trans_le (poly_nonneg k hx).1
  have ha := (ratio_bounds k hx).1
  have hp := zero_lt_one.trans_le (kernel_one hs ha hb hz.1)
  have hr := (first_bounds hm).1
  have hr' := (first_bounds hs).1
  rw [site_eq hs k hx,poly_split k hx,Real.log_mul hu.ne' hp.ne',Real.log_mul hu.ne'
    (by positivity)]
  linarith only [h.2 z hz]

end GraphClustering.Pressure
end
