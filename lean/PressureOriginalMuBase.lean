module

public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! Weighted degrees and the scalar stationarity equation of the pressure maximum. -/

@[expose] public section
noncomputable section
open Finset Filter Real
open scoped Topology Classical
namespace GraphClustering.Pressure.Original

variable {w c : ℕ → ℝ} {a b h x y D R : ℝ}


structure Law (w c : ℕ → ℝ) (a : ℝ) : Prop where
  mass : HasSum w 1
  nonneg : ∀ k, 0 ≤ w k
  pos : 0 < w 1
  signal : ∀ k, 0 ≤ c k
  one : 0 < c 1
  bounded : ∀ k, c k ≤ 2
  first : Summable (fun k => w k * k)
  coeff : 0 < a

def response (c : ℕ → ℝ) (h : ℝ) (k : ℕ) := c k * tanh (k*h)

def score (w c : ℕ → ℝ) (h b : ℝ) : ℝ :=
  ∑' k, w k * (response c h k / (1 + b*response c h k))

def mu (w c : ℕ → ℝ) (a h : ℝ) : ℝ :=
  if he : ∃ u, 0 ≤ u ∧ a*u = score w c h u then he.choose else 0

def lowerRate (w c : ℕ → ℝ) (a R : ℝ) :=
  w 1*c 1 / cosh R^2 / (1+4/a)^2 / (a+4)

def numerator (c : ℕ → ℝ) (h b : ℝ) (k : ℕ) :=
  c k*k/cosh (k*h)^2 / (1+b*c k*tanh (k*h))^2

def denominator (c : ℕ → ℝ) (h b : ℝ) (k : ℕ) :=
  (c k*tanh (k*h)/(1+b*c k*tanh (k*h)))^2

def muSlope (w c : ℕ → ℝ) (a h : ℝ) :=
  (∑' k, w k * numerator c h (mu w c a h) k) /
  (a + ∑' k, w k * denominator c h (mu w c a h) k)

theorem tanh_pos (hh : 0 < h) : 0 < tanh h := by
  rw [Real.tanh_eq]
  exact div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))) (by positivity)

theorem tanh_nonneg (hh : 0 ≤ h) : 0 ≤ tanh h := by
  rcases hh.eq_or_lt with he|he
  · rw [← he,Real.tanh_zero]
  exact (tanh_pos he).le

theorem sinh_deriv (h : ℝ) : HasDerivAt sinh (cosh h) h := by
  rw [show sinh = fun x => (exp x - exp (-x)) / 2 from funext Real.sinh_eq, Real.cosh_eq]
  simpa using ((Real.hasDerivAt_exp h).sub (hasDerivAt_id' h).neg.exp).div_const 2

theorem cosh_deriv (h : ℝ) : HasDerivAt cosh (sinh h) h := by
  rw [show cosh = fun x => (exp x + exp (-x)) / 2 from funext Real.cosh_eq, Real.sinh_eq]
  simpa [sub_eq_add_neg] using
    ((Real.hasDerivAt_exp h).add (hasDerivAt_id' h).neg.exp).div_const 2

theorem tanh_deriv (h : ℝ) : HasDerivAt tanh (1 / cosh h ^ 2) h := by
  rw [show tanh = fun x => sinh x / cosh x from funext Real.tanh_eq_sinh_div_cosh]
  simpa only [← sq,Real.cosh_sq_sub_sinh_sq] using
    (sinh_deriv h).fun_div (cosh_deriv h) (cosh_pos h).ne'

theorem tanh_add (hx : 0 ≤ x) (hy : 0 ≤ y) :
    tanh (x+y) = (tanh x+tanh y)/(1+tanh x*tanh y) := by
  have hp := cosh_pos x
  have hq := cosh_pos y
  have hl : 0 < 1+tanh x*tanh y := add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg (tanh_nonneg hx) (tanh_nonneg hy))
  rw [eq_div_iff hl.ne',Real.tanh_eq_sinh_div_cosh]
  have hz := cosh_pos (x+y)
  rw [div_mul_eq_mul_div,div_eq_iff hz.ne',sinh_add,cosh_add,
    Real.tanh_eq_sinh_div_cosh,Real.tanh_eq_sinh_div_cosh]
  field_simp

theorem tanh_mul_le (k : ℕ) (hh : 0 ≤ h) : tanh (k*h) ≤ k*tanh h := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hx : 0 ≤ (k:ℝ)*h := by positivity
    rw [Nat.cast_succ,add_mul,one_mul,tanh_add hx hh,add_mul,one_mul]
    have hn := tanh_nonneg hx
    have hm := tanh_nonneg hh
    exact (div_le_self (by positivity) (le_add_of_nonneg_right (by positivity))).trans
      (add_le_add ih le_rfl)

theorem deriv_response (c : ℕ → ℝ) (k : ℕ) (h : ℝ) :
    HasDerivAt (fun x => response c x k) (c k*k/cosh (k*h)^2) h := by
  have hd := (tanh_deriv (k*h)).comp h ((hasDerivAt_id' h).const_mul (k:ℝ))
  exact (hd.const_mul (c k)).congr_deriv (by ring)

namespace Law

variable (H : Law w c a)
include H

theorem response_nonneg (hh : 0 ≤ h) (k : ℕ) : 0 ≤ response c h k :=
  mul_nonneg (H.signal k) (tanh_nonneg (by positivity))

theorem response_le (k : ℕ) (h : ℝ) : response c h k ≤ 2 :=
  (mul_le_of_le_one_right (H.signal k) (Real.tanh_lt_one _).le).trans (H.bounded k)

theorem denom_pos (hh : 0 ≤ h) (hb : 0 ≤ b) (k : ℕ) :
    0 < 1 + b*response c h k :=
  add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hb (H.response_nonneg hh k))

theorem lowerRate_pos (R : ℝ) : 0 < lowerRate w c a R := by
  have := H.coeff
  have := H.one
  have := H.pos
  have := cosh_pos R
  unfold lowerRate
  positivity

end Law

end GraphClustering.Pressure.Original
end
