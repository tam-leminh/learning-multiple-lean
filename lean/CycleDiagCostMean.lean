module

public import CycleDiagCostLocal
public import CycleDiagNetCost

/-! Bounds on the two coordinate factors at a mean position. At an
unbroken position the pair of factors gives precisely the square root
of the absolute signal level. -/

@[expose] public section
noncomputable section
namespace GraphClustering.Cycle.Diag
open Matrix Finset

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {M : ℕ} {A : Coordinate ι κ} {C L : ℝ}

omit [DecidableEq ι] in
theorem unbroken_mean (A : Coordinate ι κ) :
    Real.sqrt A.ν * |A.X ⬝ᵥ (A.H *ᵥ A.X)|^((1:ℝ)/2) *
      |A.U ⬝ᵥ ((1 : Matrix κ κ ℝ) *ᵥ A.U)|^((1:ℝ)/2) = Real.sqrt |A.level| := by
  rw [Coordinate.level, signal, one_mulVec, abs_mul, abs_mul, abs_of_nonneg A.strength,
    Real.sqrt_mul (mul_nonneg A.strength (abs_nonneg _)), Real.sqrt_mul A.strength,
    Real.sqrt_eq_rpow |A.X ⬝ᵥ (A.H *ᵥ A.X)|, Real.sqrt_eq_rpow |A.U ⬝ᵥ A.U|]

omit [DecidableEq κ] in
theorem row_mean_single (hC : 1 ≤ C) (hL : 1 ≤ L) (hA : Bounds M C L A) :
    |A.X ⬝ᵥ (A.H *ᵥ A.X)|^((1:ℝ)/2) ≤ C * Real.sqrt L := by
  have hc := zero_le_one.trans hC
  have hl := zero_le_one.trans hL
  let Y := A.H *ᵥ A.X
  have hs : (A.X ⬝ᵥ Y)^2 ≤ (A.X ⬝ᵥ A.X) * (Y ⬝ᵥ Y) := by
    simpa only [dotProduct, sq] using sum_mul_sq_le_sq_mul_sq univ A.X Y
  have hy : 0 ≤ Y ⬝ᵥ Y := sum_nonneg fun i _ => mul_self_nonneg _
  rw [← Real.sqrt_eq_rpow, Real.sqrt_le_iff]
  refine ⟨by positivity, abs_le_of_sq_le_sq (hs.trans ?_) (by positivity)⟩
  refine (mul_le_mul (Real.sqrt_le_iff.mp hA.x).2
    (Real.sqrt_le_iff.mp hA.hx).2 hy (sq_nonneg _)).trans_eq ?_
  rw [mul_pow C (Real.sqrt L), Real.sq_sqrt hl]
  ring

theorem col_mean_single (hC : 1 ≤ C) (hL : 1 ≤ L) (hA : Bounds M C L A) :
    |A.U ⬝ᵥ ((1 : Matrix κ κ ℝ) *ᵥ A.U)|^((1:ℝ)/2) ≤ C * Real.sqrt L := by
  have hu : 0 ≤ A.U ⬝ᵥ A.U := sum_nonneg fun i _ => mul_self_nonneg _
  rw [one_mulVec, abs_of_nonneg hu, ← Real.sqrt_eq_rpow]
  exact hA.u.trans (le_mul_of_one_le_right (zero_le_one.trans hC) (Real.one_le_sqrt.mpr hL))

theorem fixed_slot (hC : 1 ≤ C) (hL : 1 ≤ L) (hn : 0 < (Fintype.card ι : ℝ))
    (hm : 0 < (Fintype.card κ : ℝ)) (ha : Aspect ι κ C) (hA : Bounds M C L A)
    (b c : Prop) [Decidable b] [Decidable c] :
    Real.sqrt A.ν *
      (if b then C * L * (Fintype.card ι : ℝ)^(-(1:ℝ)/6)
       else |A.X ⬝ᵥ (A.H *ᵥ A.X)|^((1:ℝ)/2)) *
      (if c then C * L * (Fintype.card κ : ℝ)^(-(1:ℝ)/6)
       else |A.U ⬝ᵥ ((1 : Matrix κ κ ℝ) *ᵥ A.U)|^((1:ℝ)/2)) ≤
    Real.sqrt (max 1 |A.level|) *
      ((if b then C^4 * (L * Real.sqrt L) * (Fintype.card ι : ℝ)^(-(1:ℝ)/6) else 1) *
       (if c then C^4 * (L * Real.sqrt L) * (Fintype.card ι : ℝ)^(-(1:ℝ)/6) else 1)) := by
  have hc := zero_le_one.trans hC
  have hl := zero_le_one.trans hL
  have hs : Real.sqrt A.ν ≤ C :=
    (Real.sqrt_le_sqrt hA.nu).trans (Real.sqrt_le_self_iff.mpr (Or.inr hC))
  have hk : 1 ≤ Real.sqrt (max 1 |A.level|) := Real.one_le_sqrt.mpr (le_max_left _ _)
  have hx := broken_mean_cost hC hL hn hn (le_mul_of_one_le_left hn.le hC)
  have hy := broken_mean_cost hC hL hn hm ha.lower
  by_cases hb : b <;> by_cases hd : c
  · rw [ite_eq_left hb, ite_eq_left hd, ite_eq_left hb, ite_eq_left hd]
    exact (two_broken_mean hC hL hn hs (by positivity) (by positivity) hx hy).trans
      (le_mul_of_one_le_left (by positivity) hk)
  · rw [ite_eq_left hb, ite_eq_right hd, ite_eq_left hb, ite_eq_right hd, mul_one]
    exact (one_broken_mean hC hL hn hs (by positivity) (by positivity) hx
      (col_mean_single hC hL hA)).trans (le_mul_of_one_le_left (by positivity) hk)
  · rw [ite_eq_right hb, ite_eq_left hd, ite_eq_right hb, ite_eq_left hd, one_mul,
      mul_right_comm]
    exact (one_broken_mean hC hL hn hs (by positivity) (by positivity) hy
      (row_mean_single hC hL hA)).trans (le_mul_of_one_le_left (by positivity) hk)
  · rw [ite_eq_right hb, ite_eq_right hd, ite_eq_right hb, ite_eq_right hd,
      mul_one, mul_one, unbroken_mean]
    exact Real.sqrt_le_sqrt (le_max_right _ _)

end GraphClustering.Cycle.Diag
end
