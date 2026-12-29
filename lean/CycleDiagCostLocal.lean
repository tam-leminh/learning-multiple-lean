module

public import CycleDiagCostCount

/-! Analytic bounds on one position after taking both index sums.
The normalization cancels the two fourth roots for a matched position.
A broken link saves one twelfth of a dimension power at a noise
position and one sixth at a mean position. -/

@[expose] public section
noncomputable section
namespace GraphClustering.Cycle.Diag
open Matrix Finset

variable {C n m d L : ℝ}

private theorem dimension_transfer (hC : 1 ≤ C) (hn : 0 < n) (hd : 0 < d)
    (hnd : n ≤ C * d) {e : ℝ} (he : -1 ≤ e) (he' : e ≤ 0) :
    d^e ≤ C * n^e := by
  have hc := zero_lt_one.trans_le hC
  calc
    d^e = C^(-e) * (C*d)^e := by
      rw [Real.mul_rpow hc.le hd.le, ← mul_assoc, ← Real.rpow_add hc,
        neg_add_cancel, Real.rpow_zero, one_mul]
    _ ≤ _ := mul_le_mul (Real.rpow_le_self_of_one_le hC (by linarith))
      (Real.rpow_le_rpow_of_nonpos hn hnd he') (by positivity) hc.le

theorem slot_cancel (hn : 0 < n) (hm : 0 < m) :
    (Real.sqrt (n*m))^(-(1:ℝ)/2) * n^((1:ℝ)/4) * m^((1:ℝ)/4) = 1 := by
  rw [mul_assoc, ← Real.mul_rpow hn.le hm.le, Real.sqrt_eq_rpow,
    ← Real.rpow_mul (by positivity), ← Real.rpow_add (by positivity)]
  norm_num

theorem broken_noise_cost (hC : 1 ≤ C) (hn : 0 < n) (hd : 0 < d)
    (hnd : n ≤ C*d) :
    C * d^((1:ℝ)/6) ≤ d^((1:ℝ)/4) * (C^4 * n^(-(1:ℝ)/12)) := by
  have hC₀ := zero_le_one.trans hC
  have h := dimension_transfer hC hn hd hnd
    (e := -(1:ℝ)/12) (by norm_num) (by norm_num)
  calc
    _ = d^((1:ℝ)/4) * (C * d^(-(1:ℝ)/12)) := by
      rw [mul_left_comm, ← Real.rpow_add hd]
      norm_num
    _ ≤ d^((1:ℝ)/4) * (C * (C * n^(-(1:ℝ)/12))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h hC₀) (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc C, ← sq]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC (by decide : 2 ≤ 4)) (by positivity))
        (by positivity)

theorem broken_mean_cost (hC : 1 ≤ C) (hL : 1 ≤ L) (hn : 0 < n) (hd : 0 < d)
    (hnd : n ≤ C*d) :
    C * L * d^(-(1:ℝ)/6) ≤ C^2 * L * n^(-(1:ℝ)/6) := by
  have hC₀ := zero_le_one.trans hC
  have hL₀ := zero_le_one.trans hL
  have h := dimension_transfer hC hn hd hnd
    (e := -(1:ℝ)/6) (by norm_num) (by norm_num)
  exact (mul_le_mul_of_nonneg_left h (show 0 ≤ C*L by positivity)).trans_eq (by ring)

theorem one_broken_mean {s x y : ℝ}
    (hC : 1 ≤ C) (hL : 1 ≤ L) (hn : 0 < n)
    (hs : s ≤ C) (hx₀ : 0 ≤ x) (hy₀ : 0 ≤ y)
    (hx : x ≤ C^2 * L * n^(-(1:ℝ)/6)) (hy : y ≤ C * Real.sqrt L) :
    s * x * y ≤ C^4 * (L * Real.sqrt L) * n^(-(1:ℝ)/6) := by
  have hc := zero_le_one.trans hC
  have hl := zero_le_one.trans hL
  exact (mul_le_mul (mul_le_mul hs hx hx₀ hc) hy hy₀ (by positivity)).trans_eq (by ring)

theorem two_broken_mean {s x y : ℝ}
    (hC : 1 ≤ C) (hL : 1 ≤ L) (hn : 0 < n)
    (hs : s ≤ C) (hx₀ : 0 ≤ x) (hy₀ : 0 ≤ y)
    (hx : x ≤ C^2 * L * n^(-(1:ℝ)/6)) (hy : y ≤ C^2 * L * n^(-(1:ℝ)/6)) :
    s * x * y ≤ C^4 * (L * Real.sqrt L) * n^(-(1:ℝ)/6) *
        (C^4 * (L * Real.sqrt L) * n^(-(1:ℝ)/6)) := by
  have hc := zero_le_one.trans hC
  have hl := zero_le_one.trans hL
  have h : C^3 ≤ C^4 * Real.sqrt L :=
    (pow_le_pow_right₀ hC (by decide : 3 ≤ 4)).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_sqrt.mpr hL))
  have hb : C * (C^2 * L * n^(-(1:ℝ)/6)) ≤ C^4 * (L * Real.sqrt L) * n^(-(1:ℝ)/6) := by
    convert mul_le_mul_of_nonneg_right h (show 0 ≤ L * n^(-(1:ℝ)/6) by positivity) using 1 <;> ring
  exact mul_le_mul ((mul_le_mul hs hx hx₀ hc).trans hb)
    ((le_mul_of_one_le_left hy₀ hC).trans
      ((mul_le_mul_of_nonneg_left hy hc).trans hb)) hy₀ (by positivity)

end GraphClustering.Cycle.Diag
end
