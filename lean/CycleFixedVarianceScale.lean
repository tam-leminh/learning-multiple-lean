module

public import CycleMean

/-! Convert the loss of one free vertex in a slot count into the factor
1/n after the normalization by powers of the two dimensions. -/

@[expose] public section
namespace GraphClustering.Cycle
noncomputable section

variable {n p D M a b : ℕ} {d : ℝ}

theorem fixed_scale_lower (hD : 1 ≤ D) (hnp : n ≤ D*p) :
    (n : ℝ) ≤ D * cycleScale (Fin n) (Fin p) := by
  have h : (n : ℝ) ≤ (D : ℝ) ^ 2 * p := by
    exact_mod_cast hnp.trans (Nat.mul_le_mul_right p (show D ≤ D ^ 2 by
      rw [sq]
      exact Nat.le_mul_of_pos_left D hD))
  simp only [cycleScale, Fintype.card_fin]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) n)]

theorem fixed_scale_bound (hD : 1 ≤ D) (hn : 0 < n) (hnp : n ≤ D*p)
    (hd : 1 ≤ d) (ha : 1 ≤ a) (hb : b ≤ a) (haM : a ≤ 2*M) :
    ((D*n : ℕ) : ℝ)^(a+b-1) * (d / Real.sqrt n)^(2*b) ≤
      (D : ℝ)^(3*a) * (d^(4*M) / n) * cycleScale (Fin n) (Fin p)^a := by
  have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hN : 0 ≤ cycleScale (Fin n) (Fin p) := Real.sqrt_nonneg _
  have hd' : 0 ≤ d := by linarith
  rw [Nat.cast_mul, mul_pow, div_pow, pow_mul (Real.sqrt _), Real.sq_sqrt hn'.le]
  calc
    _ = (D : ℝ)^(a+b-1) * d^(2*b) * (n : ℝ)^a / n := by
      field_simp
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ a+b), pow_add, mul_comm]
    _ ≤ (D : ℝ)^(2*a) * d^(4*M) * ((D : ℝ) * cycleScale (Fin n) (Fin p))^a / n := by
      gcongr (_ : ℝ)^?_ * d^?_ * ?_^a / _
      · omega
      · omega
      · exact fixed_scale_lower hD hnp
    _ = _ := by
      rw [mul_pow, show 3*a = 2*a + a by omega, pow_add]
      ring

end
end GraphClustering.Cycle
