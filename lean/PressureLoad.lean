module

public import PressureSeries

/-! A finite set of empirical loading moments suffices for the pressure estimate. -/

@[expose] public section
noncomputable section
open Finset Filter Real GraphClustering.PairCount
open scoped Topology Classical
namespace GraphClustering.Pressure

variable {k : ℕ} {x y ρ b c A : ℝ}
open MeasureTheory
variable {z t q r α : ℝ} {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]


structure Coeff where
  l : ℝ
  q : ℝ
  w : ℝ

def fourth (μ : Measure ℝ) := ∫ y, y^4 ∂μ
def Coeff.error (a : Coeff) (μ : Measure ℝ) (z : ℝ) :=
  a.l*(z-first μ) + a.q*(z^2-second μ) + a.w*(z^4-fourth μ)

def Coeff.bounded (a : Coeff) (M : ℝ) :=
  |a.l| ≤ M ∧ |a.q| ≤ M ∧ |a.w| ≤ M

def kernel (ν : Measure ℝ) (α b z : ℝ) := loadingA ν b z + α*loadingB ν b z

def LoadBound (μ ν : Measure ℝ) (α b γ : ℝ) (a : Coeff) :=
  a.bounded (10*(α^2+b^2)) ∧ ∀ z ∈ Set.Icc (0:ℝ) (√2),
    log (kernel ν α b z) ≤ b^2*second μ*second ν/2 + log (1+α*b*(first μ*first ν))
      - γ*(second μ-1) + a.error μ z

theorem first_bounds (h : supported μ) : 0 ≤ first μ ∧ first μ ≤ 2 := by
  obtain ⟨hr,hr',_⟩ := loading_moments h
  exact ⟨hr,hr'.trans (by norm_num [Real.sqrt_le_iff])⟩

theorem second_bounds (h : supported μ) : 0 ≤ second μ ∧ second μ ≤ 2 :=
  ⟨(loading_moments h).2.2.1,(loading_moments h).2.2.2.1⟩

theorem kernel_one (hs : supported ν) (ha : 0 ≤ α) (hb : 0 ≤ b) (hz : 0 ≤ z) :
    1 ≤ kernel ν α b z := by
  have hA : 1 ≤ loadingA ν b z := by
    simpa only [loadingA,integral_const,probReal_univ,one_smul] using (integral_mono (μ := ν) (integrable_const (1:ℝ))
      (loading_integrable hs (show Continuous (fun y => cosh (b*z*y)) by fun_prop))
      (fun y => show 1 ≤ cosh (b*z*y) by
        rw [Real.cosh_eq]
        linarith [Real.add_one_le_exp (b*z*y),Real.add_one_le_exp (-(b*z*y))]))
  have hB : 0 ≤ loadingB ν b z := by
    apply integral_nonneg_of_ae
    filter_upwards [hs] with y hy
    rw [Real.sinh_eq]
    exact div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_self
      (mul_nonneg (mul_nonneg hb hz) hy.1)))) (by norm_num)
  exact hA.trans (le_add_of_nonneg_right (mul_nonneg ha hB))

theorem e_bound (ha : 0 ≤ α) (hb : 0 ≤ b) (hr : 0 ≤ r) (hr' : r ≤ 2)
    (ht : 1 ≤ t) : 0 ≤ α*b*r/t ∧ α*b*r/t ≤ α^2+b^2 := by
  have h : 0 < t := by linarith
  refine ⟨by positivity,(div_le_self (by positivity) ht).trans ?_⟩
  linarith only [mul_le_mul_of_nonneg_left hr' (mul_nonneg ha hb),sq_nonneg (α-b)]

theorem cross_load (hm : supported μ) (hs : supported ν) (hq : 2/3 ≤ second ν)
    (ha : 0 ≤ α) (hb : 0 ≤ b) : ∃ a, LoadBound μ ν α b 0 a := by
  let v := 1+α*b*(first μ*first ν)
  obtain ⟨hr,hr'⟩ := first_bounds hs
  have h₁ := (first_bounds hm).1
  have hv : 1 ≤ v := le_add_of_nonneg_right (by positivity)
  have hp := zero_lt_one.trans_le hv
  refine ⟨⟨α*b*first ν/v,b^2*second ν/2,0⟩,?_,?_⟩
  · obtain ⟨he,he'⟩ := e_bound ha hb hr hr' hv
    obtain ⟨h₂,h₃⟩ := second_bounds hs
    have ht := mul_le_mul_of_nonneg_left h₃ (sq_nonneg b)
    simp only [Coeff.bounded,abs_of_nonneg he,abs_of_nonneg
      (by positivity : 0 ≤ b^2*second ν/2),abs_zero]
    constructor
    · linarith [sq_nonneg b,sq_nonneg α]
    constructor
    · linarith [sq_nonneg b,sq_nonneg α]
    · positivity
  intro z hz
  have hz' := hz.1
  obtain ⟨hA,hB⟩ := cross_kernel hs hq hb hz.1
  have hu : 0 < 1+α*b*(z*first ν) := by positivity
  have he : kernel ν α b z ≤ exp (b^2*z^2*second ν/2)*(1+α*b*(z*first ν)) := by
    exact (add_le_add hA (mul_le_mul_of_nonneg_left hB ha)).trans_eq (by ring)
  refine (Real.log_le_log (zero_lt_one.trans_le (kernel_one hs ha hb hz.1)) he).trans ?_
  rw [Real.log_mul (exp_pos _).ne' hu.ne',Real.log_exp]
  have ht := log_tangent hu hp
  change log (1+α*b*(z*first ν)) - log (1+α*b*(first μ*first ν)) ≤ _ at ht
  simp only [Coeff.error,zero_mul,sub_zero,add_zero]
  rw [show (1+α*b*(z*first ν)-v)/v = α*b*first ν/v*(z-first μ) by
    unfold v; ring] at ht
  linarith only [ht]

end GraphClustering.Pressure
end
