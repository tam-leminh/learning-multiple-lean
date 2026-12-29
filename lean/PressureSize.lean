module

public import PressureConditional

/-! A uniform polynomial envelope for the degree coefficients. -/

@[expose] public section
noncomputable section
open Finset Filter Real GraphClustering.PairCount
open scoped Topology Classical
namespace GraphClustering.Pressure

variable {k : ℕ} {x y ρ b c A : ℝ}
open MeasureTheory GraphClustering.Degree
variable {ℓ : ℕ} {η : Param ℓ} {e e' : Triple ℓ} {δ R τ B M γ : ℝ}
variable {μ ν : ℕ → Measure ℝ}


def envelope (ρ A : ℝ) := 20+ρ⁻¹+8*A+8*A⁻¹

theorem u_bounds (hr : 0 < ρ) (x b : ℝ) : 0 ≤ u ρ x ∧ u ρ x ≤ x^2+b^2 := by
  have hp := penalty_pos hr x
  have hh : 1 ≤ penalty ρ x := le_add_of_nonneg_right (by positivity)
  unfold u
  exact ⟨by positivity,(div_le_self (sq_nonneg _) (by linarith)).trans
    (le_add_of_nonneg_right (sq_nonneg _))⟩

theorem u_coeff (hr : 0 < ρ) (hc : 0 ≤ c) (hc' : c ≤ 4) (hA : 0 < A) (k : ℕ) :
    |(k:ℝ)*(k-1-1/ρ+c*A)| ≤ (2+ρ⁻¹+4*A)*scale k := by
  obtain ⟨h₁,h₂,h₃⟩ := scale_ge k
  have hp : 0 ≤ scale k := by linarith
  have ht := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ ρ⁻¹ by positivity)
  have hs : (k:ℝ)*c*A ≤ scale k*4*A := by gcongr
  rw [abs_le,one_div]
  constructor <;> linarith [sq_nonneg (k:ℝ),show 0 ≤ (k:ℝ)*c*A by positivity,
    show 0 ≤ scale k*A by positivity, show 0 ≤ (k:ℝ)*ρ⁻¹ by positivity]

theorem square_loss_bound (hA : 0 < A) (x b : ℝ) :
    |b^2/(2*A) - (b-A*x)^2/(8*A)| ≤ (A+A⁻¹)*(x^2+b^2) := by
  rw [abs_le]
  constructor <;> field_simp <;>
    linarith only [sq_nonneg (b+A*x),sq_nonneg (b-A*x),sq_nonneg b,sq_nonneg (A*x),
      sq_nonneg x,sq_nonneg (A*b)]

theorem upper_bound (hr : 0 < ρ) (hc : 0 ≤ c) (hc' : c ≤ 4) (hA : 0 < A)
    (k : ℕ) (x b : ℝ) :
    |upper ρ c A k x b| ≤ (2+ρ⁻¹+4*A+4*(A+A⁻¹))*(x^2+b^2)*scale k := by
  have h₀ : 0 ≤ scale k := by unfold scale; positivity
  have hk := (scale_ge k).2.1
  have ht : (k:ℝ)*c ≤ scale k*4 := by gcongr
  obtain ⟨hu,hu'⟩ := u_bounds hr x b
  rw [upper]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg hu,abs_mul ((k:ℝ)*c),abs_of_nonneg (by positivity : 0 ≤ (k:ℝ)*c)]
  refine (add_le_add (mul_le_mul (u_coeff hr hc hc' hA k) hu' hu
    (by positivity))
    (mul_le_mul ht (square_loss_bound hA x b) (abs_nonneg _)
    (by unfold scale; positivity))).trans_eq ?_
  ring

theorem major_bound (h : Laws η e μ) (h' : Laws η e' ν) (hp : LoadingPair μ ν b γ)
    (hr : 0 < ρ) (hA : 0 < A) (hb : 0 ≤ b) (k : ℕ) (x : ℝ) :
    |major η e e' ρ A x b γ k| ≤ envelope ρ A*(x^2+b^2)*scale k := by
  obtain ⟨hc,hc',hq,hq',h₁,h₂⟩ := cross_bounds h h' k
  have h₃ : |Degree.avg η e.1 k-1| ≤ 1 := abs_le.mpr (by constructor <;> linarith)
  have ht := mul_le_mul (hp.gamma hb) h₃ (abs_nonneg _) (sq_nonneg b)
  have hv : |b^2*crossQ η e e' k/2| ≤ 2*b^2 := by
    rw [abs_of_nonneg (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hq' (sq_nonneg b)]
  have hu := upper_bound hr hc hc' hA k x b
  unfold major envelope
  refine (abs_sub _ _).trans ?_
  rw [abs_mul γ]
  have hh := mul_le_mul_of_nonneg_left (scale_ge k).1 (show 0 ≤ x^2+b^2 by positivity)
  have h₄ : 0 ≤ A⁻¹*(x^2+b^2)*scale k := by unfold scale; positivity
  linarith only [add_le_add ((abs_add_le _ _).trans (add_le_add hu hv)) ht,hh,h₄,
    sq_nonneg x,sq_nonneg b]

end GraphClustering.Pressure
end
