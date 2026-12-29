module

public import CycleComputeMoment

/-! Lemma 31. Wick correction of a product with an exponential. The translation identity is formal at every coefficient. -/

@[expose] public section
noncomputable section
open Finset Matrix MvPolynomial
open scoped Classical
namespace GraphClustering.Cycle.Compute

variable {σ : Type} [Fintype σ]
variable [DecidableEq σ]


theorem W_linForm (a y : σ → ℝ) (P : Poly σ) :
    W y (linForm a * P) = a ⬝ᵥ y * W y P - W y (drift a P) := by
  simp only [linForm, dotProduct, sum_mul, mul_assoc, smul_mul_assoc, ← smul_eq_C_mul, map_sum, map_smul,
    W_X, smul_eq_mul, mul_sub, sum_sub_distrib, drift_apply]

omit [DecidableEq σ] in
theorem drift_ep (a : σ → ℝ) (P : Poly σ) (k : ℕ) :
    drift a (P * ep (linForm a) (k+1)) =
      drift a P * ep (linForm a) (k+1) + (a ⬝ᵥ a) • (P * ep (linForm a) k) := by
  simp only [drift_apply, pderiv_mul, ep_pd, linForm_pd, dotProduct, smul_add,
    sum_add_distrib, sum_smul, sum_mul, smul_mul_assoc]
  simp only [smul_eq_C_mul, map_mul, mul_assoc, mul_left_comm P (C _)]

def expo (a y : σ → ℝ) (P : Poly σ) : PowerSeries ℝ :=
  PowerSeries.mk fun k => W y (P * ep (linForm a) k)

@[simp]
theorem expo_coeff (a y : σ → ℝ) (P : Poly σ) (k : ℕ) :
    PowerSeries.coeff k (expo a y P) = W y (P * ep (linForm a) k) :=
  PowerSeries.coeff_mk ..

def trans (a y : σ → ℝ) (P : Poly σ) : PowerSeries ℝ :=
  PowerSeries.mk fun k => (-1)^k / k.factorial * W y ((drift a ^ k) P)

@[simp]
theorem trans_coeff (a y : σ → ℝ) (P : Poly σ) (k : ℕ) :
    PowerSeries.coeff k (trans a y P) =
      (-1)^k / k.factorial * W y ((drift a ^ k) P) :=
  PowerSeries.coeff_mk ..

open PowerSeries in
theorem euler_trans (a y : σ → ℝ) (P : Poly σ) :
    euler (trans a y P) = -(PowerSeries.X * trans a y (drift a P)) := by
  apply PowerSeries.ext
  rintro (_|k)
  · rw [coeff_euler, Nat.cast_zero, zero_mul, map_neg, coeff_zero_X_mul, neg_zero]
  rw [coeff_euler, map_neg, coeff_succ_X_mul, trans_coeff, trans_coeff, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ, pow_succ, mul_apply_eq_comp]
  field_simp

theorem expo_step (a y : σ → ℝ) (P : Poly σ) (k : ℕ) :
    ((k:ℝ)+1) * W y (P * ep (linForm a) (k+1)) =
      (a ⬝ᵥ y) * W y (P * ep (linForm a) k) - W y (drift a (P * ep (linForm a) k)) := by
  rw [← smul_eq_mul, ← map_smul, ← mul_smul_comm, ep_succ, mul_left_comm, W_linForm]

def slope (a y : σ → ℝ) : PowerSeries ℝ :=
  PowerSeries.C (a ⬝ᵥ y) - PowerSeries.C (a ⬝ᵥ a) * PowerSeries.X

open PowerSeries in
theorem euler_expo (a y : σ → ℝ) (P : Poly σ) :
    euler (expo a y P) = PowerSeries.X * (slope a y * expo a y P - expo a y (drift a P)) := by
  apply PowerSeries.ext
  rintro (_|k)
  · rw [coeff_euler, Nat.cast_zero, zero_mul, coeff_zero_X_mul]
  rw [coeff_euler, Nat.cast_add, Nat.cast_one, expo_coeff, expo_step, coeff_succ_X_mul,
    map_sub, slope, sub_mul, map_sub, PowerSeries.coeff_C_mul, mul_assoc, PowerSeries.coeff_C_mul]
  cases k with
  | zero => simp [coeff_zero_X_mul]
  | succ k =>
    rw [coeff_succ_X_mul, expo_coeff, expo_coeff, expo_coeff, drift_ep, map_add, map_smul,
      smul_eq_mul]
    ring

omit [DecidableEq σ] in
@[simp]
theorem drift_one (a : σ → ℝ) : drift a 1 = 0 := by simp [drift_apply]

@[simp]
theorem expo_zero (a y : σ → ℝ) : expo a y 0 = 0 :=
  PowerSeries.ext fun k => by simp

theorem euler_expo_trans (a y : σ → ℝ) (P : Poly σ) :
    euler (expo a y 1 * trans a y P) =
      PowerSeries.X * (slope a y * (expo a y 1 * trans a y P) -
        expo a y 1 * trans a y (drift a P)) := by
  rw [euler_mul, euler_expo, drift_one, expo_zero, euler_trans]
  ring

open PowerSeries in
theorem translate (a y : σ → ℝ) (P : Poly σ) :
    expo a y P = expo a y 1 * trans a y P := by
  apply PowerSeries.ext
  intro n
  induction n using Nat.strong_induction_on generalizing P with
  | ind n ih =>
    cases n with
    | zero => simp [coeff_mul_range, W]
    | succ n =>
      apply mul_left_cancel₀ (show ((n+1:ℕ):ℝ) ≠ 0 from Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
      rw [← coeff_euler, ← coeff_euler, euler_expo, euler_expo_trans,
        coeff_succ_X_mul, coeff_succ_X_mul, map_sub, map_sub,
        coeff_mul_congr _ (fun j hj => ih j (Nat.lt_succ_of_le hj) P),
        ih n (Nat.lt_succ_self _) (drift a P)]

end GraphClustering.Cycle.Compute
end
