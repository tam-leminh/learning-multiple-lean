module

public import PairTangent

/-! Polynomials for averaging the two product signs. -/

@[expose] public section
noncomputable section
open Finset Filter Real GraphClustering.PairCount
open scoped Topology Classical
namespace GraphClustering.Pressure

variable {k : ℕ} {x y ρ b c A : ℝ}


def evenP (k : ℕ) (x : ℝ) := ((1+x)^k + (1-x)^k)/2
def oddP (k : ℕ) (x : ℝ) := ((1+x)^k - (1-x)^k)/2
def poly (k : ℕ) (x y : ℝ) := evenP k x + y * oddP k x
def top (k : ℕ) (x y : ℝ) := oddP k x + y * evenP k x

theorem even_succ (k : ℕ) (x : ℝ) : evenP (k+1) x = evenP k x + x*oddP k x := by
  unfold evenP oddP; rw [pow_succ,pow_succ (1-x)]; ring

theorem odd_succ (k : ℕ) (x : ℝ) : oddP (k+1) x = oddP k x + x*evenP k x := by
  unfold evenP oddP; rw [pow_succ,pow_succ (1-x)]; ring

theorem poly_succ (k : ℕ) (x y : ℝ) :
    poly (k+1) x y = poly k x y + x*top k x y := by
  unfold poly top; rw [even_succ,odd_succ]; ring

theorem poly_nonneg (k : ℕ) (hx : 0 ≤ x) :
    1 ≤ evenP k x ∧ 0 ≤ oddP k x ∧ oddP k x ≤ k*x*evenP k x := by
  induction k with
  | zero => simp [evenP,oddP]
  | succ k ih =>
    obtain ⟨h₁,h₂,h₃⟩ := ih
    rw [even_succ,odd_succ,Nat.cast_succ]
    refine ⟨h₁.trans (le_add_of_nonneg_right (mul_nonneg hx h₂)),by
      have := zero_le_one.trans h₁
      positivity,?_⟩
    linarith only [h₃,show 0 ≤ ((k:ℝ)+1)*x*(x*oddP k x) by positivity]

theorem poly_pos (k : ℕ) (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 < poly k x y := by
  obtain ⟨h₁,h₂,_⟩ := poly_nonneg k hx
  exact zero_lt_one.trans_le (h₁.trans (le_add_of_nonneg_right (mul_nonneg hy h₂)))

theorem top_nonneg (k : ℕ) (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ top k x y :=
  add_nonneg (poly_nonneg k hx).2.1 (mul_nonneg hy (zero_le_one.trans (poly_nonneg k hx).1))

theorem odd_bound (k : ℕ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    oddP k x ≤ k*x*poly k x y := by
  obtain ⟨_,h₂,h₃⟩ := poly_nonneg k hx
  exact h₃.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg hy h₂))
    (by positivity : 0 ≤ (k:ℝ)*x))

theorem top_bound (k : ℕ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    top k x y ≤ (k*x+y)*poly k x y := by
  have h := (poly_nonneg k hx).2.1
  rw [top,add_mul]
  exact add_le_add (odd_bound k hx hy)
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg hy h)) hy)

theorem scalar_tangent {s t : ℝ} (hx : 0 ≤ x) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    s/(1+x*s) - t/(1+x*t) ≤ (s-t)/(1+x*t)^2 := by
  have h₁ : 0 < 1+x*s := by positivity
  have h₂ : 0 < 1+x*t := by positivity
  field_simp
  linarith only [mul_nonneg hx (sq_nonneg (s-t))]

theorem dlog_bound (k : ℕ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hr : 0 < ρ) :
    top k x y / poly (k+1) x y - x/(ρ+x^2) ≤ ((k*x+y)-x/ρ)/(penalty ρ x)^2 := by
  have hp := poly_pos k hx hy
  have ht := top_nonneg k hx hy
  let s := top k x y / poly k x y
  have h : s ≤ (k:ℝ)*x+y := (div_le_iff₀ hp).mpr (top_bound k hx hy)
  have hu : s/(1+x*s) = top k x y / poly (k+1) x y := by
    rw [poly_succ]
    unfold s
    field_simp
  have hv : (x/ρ)/(1+x*(x/ρ)) = x/(ρ+x^2) := by field_simp
  have hh := scalar_tangent hx (show 0 ≤ s by unfold s; positivity)
    (show 0 ≤ x/ρ by positivity)
  rw [hu,hv,show 1+x*(x/ρ) = penalty ρ x by unfold penalty; ring] at hh
  exact hh.trans (div_le_div_of_nonneg_right (sub_le_sub h le_rfl) (sq_nonneg _))

end GraphClustering.Pressure
end
