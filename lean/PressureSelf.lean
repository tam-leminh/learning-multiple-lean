module

public import PressureLoad

/-! Uniform coefficients in the pointwise version of the common loading estimate. -/

@[expose] public section
noncomputable section
open Finset Filter Real GraphClustering.PairCount
open scoped Topology Classical
namespace GraphClustering.Pressure

variable {k : ℕ} {x y ρ b c A : ℝ}
open MeasureTheory
variable {z t q r α : ℝ} {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]


def tiltD (r q m α b : ℝ) :=
  α*b*b^2*max (21/100*m-r*q/2) 0*√2/(1+α*b*r*√2)
def tiltF (r α b : ℝ) :=
  (α*b)^2*r^2/(2*(1+α*b*r^2)*(1+α*b*r*√2))
def tiltE (r α b : ℝ) := α*b*r/(1+α*b*r^2)

theorem even_abs (hq : 0 ≤ q) (hq' : q ≤ 2) : |evenCoeff q| ≤ 1 := by
  unfold evenCoeff
  split_ifs with h
  · have h₁ : max (4/5-q) 0 ≤ 1 := max_le (by linarith) zero_le_one
    rw [abs_of_nonneg (by positivity)]
    nlinarith [le_max_right (4/5-q) (0:ℝ)]
  · rw [abs_div,abs_neg,abs_of_nonneg
      (mul_nonneg hq (by linarith : 0 ≤ q-4/5)),abs_of_pos (by positivity),div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg q]

theorem tiltD_bounds {m : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 2) (hq : 0 ≤ q)
    (hm : m ≤ 2*r) (ha : 0 ≤ α) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    0 ≤ tiltD r q m α b ∧ tiltD r q m α b ≤ α^2+b^2 := by
  have ht : max (21/100*m-r*q/2) 0 ≤ 1 :=
    max_le (by nlinarith [mul_nonneg hr hq]) zero_le_one
  unfold tiltD
  refine ⟨by positivity,(div_le_self (by positivity) (le_add_of_nonneg_right
    (by positivity))).trans ?_⟩
  have hh : b^2 ≤ 1 := pow_le_one₀ hb hb'
  have hu : √2 ≤ 2 := by norm_num [Real.sqrt_le_iff]
  refine le_trans (b := α*b*1*1*2) ?_ ?_
  · gcongr
  · linarith [sq_nonneg (α-b)]

theorem tiltF_bounds (hr : 0 ≤ r) (hr' : r^2 ≤ 2) (ha : 0 ≤ α) (hb : 0 ≤ b)
    (hb' : b ≤ 1) :
    0 ≤ tiltF r α b ∧ tiltF r α b ≤ α^2 := by
  unfold tiltF
  refine ⟨by positivity,?_⟩
  have h₁ : 1 ≤ 1+α*b*r^2 := le_add_of_nonneg_right (by positivity)
  have h₂ : 1 ≤ 1+α*b*r*√2 := le_add_of_nonneg_right (by positivity)
  rw [div_le_iff₀ (by positivity),mul_pow]
  have h₃ : b^2 ≤ 1 := pow_le_one₀ hb hb'
  refine le_trans (b := α^2*1*2) ?_ ?_
  · gcongr
  · rw [mul_one]
    gcongr
    exact le_trans (le_mul_of_one_le_right (by norm_num) h₁) (le_mul_of_one_le_right (by positivity) h₂)

def selfCoeff (r q m α b : ℝ) : Coeff :=
  ⟨tiltE r α b + 2*tiltF r α b*r, b^2*q/2+tiltD r q m α b-tiltF r α b,
    b^4*evenCoeff q⟩

theorem selfCoeff_bounds {m : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 2) (hq : 0 ≤ q)
    (hq' : q ≤ 2) (hv : r^2 ≤ q) (hm : m ≤ 2*r)
    (ha : 0 ≤ α) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    (selfCoeff r q m α b).bounded (10*(α^2+b^2)) := by
  obtain ⟨h₁,h₂⟩ := tiltD_bounds hr hr' hq hm ha hb hb'
  obtain ⟨h₃,h₄⟩ := tiltF_bounds hr (hv.trans hq') ha hb hb'
  have hh : 0 ≤ tiltE r α b ∧ tiltE r α b ≤ α^2+b^2 :=
    e_bound ha hb hr hr' (le_add_of_nonneg_right (by positivity))
  simp only [Coeff.bounded,selfCoeff]
  refine ⟨?_,?_,?_⟩
  · rw [abs_of_nonneg (add_nonneg hh.1 (by positivity))]
    linarith [hh.2,sq_nonneg b,sq_nonneg α,mul_le_mul_of_nonneg_left hr' h₃]
  · rw [abs_le]
    constructor <;> linarith [sq_nonneg b,sq_nonneg α,mul_nonneg (sq_nonneg b) hq,
      mul_le_mul_of_nonneg_left hq' (sq_nonneg b)]
  · rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ b^4)]
    refine (mul_le_of_le_one_right (by positivity) (even_abs hq hq')).trans ?_
    linarith [pow_le_pow_of_le_one hb hb' (show 2 ≤ 4 by decide),sq_nonneg α,sq_nonneg b]

theorem self_load (hs : supported μ) (ha : 0 ≤ α) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    ∃ a, LoadBound μ μ α b (3/32*b^4) a := by
  let r := first μ
  let q := second μ
  let m := ∫ y, y^3 ∂μ
  let n := fourth μ
  obtain ⟨hr,hr2,hq,hq2,hrq,hv,hm,hn,hn2,hc⟩ := loading_moments hs
  refine ⟨selfCoeff r q m α b,selfCoeff_bounds hr (first_bounds hs).2 hq hq2 hv hm ha hb hb',?_⟩
  intro z hz
  obtain ⟨hl,hu,hB,hb₁⟩ := loading_kernel_bounds hs hb hb' hz
  have hz₂ := (pow_le_pow_left₀ hz.1 hz.2 2).trans_eq (Real.sq_sqrt (by norm_num))
  have hA : 0 < loadingA μ b z := lt_of_lt_of_le (by positivity) hl
  have hE : log (loadingA μ b z) ≤ b^2*q/2*z^2 + b^4*evenCoeff q*z^4 :=
    loading_even_point hq hb hb' hz.1 hz₂ hA hu
  have hO : log (1+α*loadingB μ b z/loadingA μ b z) - log (1+α*b*r^2) ≤
      tiltD r q m α b*z^2 + tiltE r α b*(z-r) - tiltF r α b*(z-r)^2 :=
    loading_odd_point hz.1 hz.2 hr hr2 hq ha hb hl hb₁ hB
  have h₁ : b^4 * (evenCoeff q*n) ≤ b^4 * evenBound q :=
    mul_le_mul_of_nonneg_left (loading_even hq hn hn2) (by positivity)
  have h₂ : tiltD r q m α b*q - tiltF r α b*(q-r^2) ≤ b^4*oddBound q :=
    loading_odd hr hr2 hq hq2 hrq hv hm hc ha hb
  have h₃ : b^4*(evenBound q+oddBound q) ≤ b^4*(-(3/32)*(q-1)) :=
    mul_le_mul_of_nonneg_left (loading_constants hq hq2) (by positivity)
  have hsplit : log (kernel μ α b z) =
      log (loadingA μ b z) + log (1+α*loadingB μ b z/loadingA μ b z) := by
    rw [← Real.log_mul hA.ne' (by positivity),mul_add,mul_one,mul_div_cancel₀ _ hA.ne']
    rfl
  rw [hsplit,← sq (first μ)]
  simp only [Coeff.error,selfCoeff]
  dsimp only [r,q,n] at hE hO h₁ h₂ h₃ ⊢
  linarith only [hE,hO,h₁,h₂,h₃]

end GraphClustering.Pressure
end
