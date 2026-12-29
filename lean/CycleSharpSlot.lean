module
public import CycleSharpCount

/-! Bounds at a single slot for (70), after normalizing the column vector. -/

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

theorem sharp_noise (hC : 1 ≤ C) (hn : 0 < n) (hd : 0 < d)
    (hnd : n ≤ C*d) :
    C * d^((1:ℝ)/8) ≤ d^((1:ℝ)/4) * (C^4 * n^(-(1:ℝ)/8)) := by
  have hC₀ := zero_le_one.trans hC
  have h := dimension_transfer hC hn hd hnd
    (e := -(1:ℝ)/8) (by norm_num) (by norm_num)
  calc
    _ = d^((1:ℝ)/4) * (C * d^(-(1:ℝ)/8)) := by
      rw [mul_left_comm, ← Real.rpow_add hd]
      norm_num
    _ ≤ d^((1:ℝ)/4) * (C * (C * n^(-(1:ℝ)/8))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h hC₀) (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc C, ← sq]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC (by decide : 2 ≤ 4)) (by positivity))
        (by positivity)

theorem sharp_mean (hC : 1 ≤ C) (hL : 1 ≤ L) (hn : 0 < n) (hd : 0 < d)
    (hnd : n ≤ C*d) :
    C * L * d^(-(1:ℝ)/8) ≤ C^2 * L * n^(-(1:ℝ)/8) := by
  have hC₀ := zero_le_one.trans hC
  have hL₀ := zero_le_one.trans hL
  have h := dimension_transfer hC hn hd hnd
    (e := -(1:ℝ)/8) (by norm_num) (by norm_num)
  exact (mul_le_mul_of_nonneg_left h (show 0 ≤ C*L by positivity)).trans_eq (by ring)

private theorem moved_index (hC : 1 ≤ C) (hn : 0 < n) (hm : 0 < m)
    (ha : n ≤ C*m) (b : Prop) [Decidable b] :
    (if b then C * m^((1:ℝ)/8) else m^((1:ℝ)/4)) ≤
      m^((1:ℝ)/4) * (if b then C^4 * n^(-(1:ℝ)/8) else 1) := by
  by_cases hb : b
  · rw [ite_eq_left hb, ite_eq_left hb]
    exact sharp_noise hC hn hm ha
  · simp [hb]

theorem sharp_moved_slot (hC : 1 ≤ C) (hn : 0 < n) (hm : 0 < m)
    (ha : n ≤ C*m) (b c : Prop) [Decidable b] [Decidable c] :
    (Real.sqrt (n*m))^(-(1:ℝ)/2) *
      (if b then C * n^((1:ℝ)/8) else n^((1:ℝ)/4)) *
      (if c then C * m^((1:ℝ)/8) else m^((1:ℝ)/4)) ≤
      (if b then C^4 * n^(-(1:ℝ)/8) else 1) *
        (if c then C^4 * n^(-(1:ℝ)/8) else 1) := by
  have hc := zero_le_one.trans hC
  have h₁ := moved_index hC hn hn (le_mul_of_one_le_left hn.le hC) b
  have h₂ := moved_index hC hn hm ha c
  refine (mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by positivity)) h₂
    (by split <;> positivity) (by split <;> positivity)).trans_eq ?_
  conv_rhs =>
    rw [← one_mul (_ * _)]
    lhs
    rw [← slot_cancel hn hm]
  ac_rfl

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {M : ℕ} {A : Coordinate ι κ} {C L : ℝ}

theorem sharp_fixed_slot (hC : 1 ≤ C) (hL : 1 ≤ L) (hn : 0 < (Fintype.card ι : ℝ))
    (hm : 0 < (Fintype.card κ : ℝ)) (ha : Aspect ι κ C) (hA : Bounds M C L A)
    (hu : Real.sqrt (A.U ⬝ᵥ A.U) = 1)
    (b c : Prop) [Decidable b] [Decidable c] :
    Real.sqrt A.ν *
      (if b then C * L * (Fintype.card ι : ℝ)^(-(1:ℝ)/8)
       else |A.X ⬝ᵥ (A.H *ᵥ A.X)|^((1:ℝ)/2)) *
      (if c then C * L * (Fintype.card κ : ℝ)^(-(1:ℝ)/8)
       else |A.U ⬝ᵥ ((1 : Matrix κ κ ℝ) *ᵥ A.U)|^((1:ℝ)/2)) ≤
    Real.sqrt (max 1 |A.level|) *
      ((if b then C^4 * L * (Fintype.card ι : ℝ)^(-(1:ℝ)/8) else 1) *
       (if c then C^4 * L * (Fintype.card ι : ℝ)^(-(1:ℝ)/8) else 1)) := by
  have hc := zero_le_one.trans hC
  have hl := zero_le_one.trans hL
  have hs : Real.sqrt A.ν ≤ C :=
    (Real.sqrt_le_sqrt hA.nu).trans (Real.sqrt_le_self_iff.mpr (Or.inr hC))
  have hk : 1 ≤ Real.sqrt (max 1 |A.level|) := Real.one_le_sqrt.mpr (le_max_left _ _)
  have hx := sharp_mean hC hL hn hn (le_mul_of_one_le_left hn.le hC)
  have hy := sharp_mean hC hL hn hm ha.lower
  have hu' : |A.U ⬝ᵥ ((1 : Matrix κ κ ℝ) *ᵥ A.U)|^((1:ℝ)/2) = 1 := by
    rw [one_mulVec, ← Real.sqrt_eq_rpow, abs_of_nonneg
      (show 0 ≤ A.U ⬝ᵥ A.U from sum_nonneg fun i _ => mul_self_nonneg _), hu]
  have hz := unbroken_mean A
  rw [hu',mul_one] at hz
  have he : C * (C^2 * L * (Fintype.card ι : ℝ)^(-(1:ℝ)/8)) ≤
      C^4 * L * (Fintype.card ι : ℝ)^(-(1:ℝ)/8) := by
    convert mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC (by decide : 3 ≤ 4))
      (show 0 ≤ L * (Fintype.card ι : ℝ)^(-(1:ℝ)/8) by positivity) using 1 <;> ring
  have hx' := (mul_le_mul hs hx (by positivity) hc).trans he
  have hy' := hy.trans ((le_mul_of_one_le_left (by positivity) hC).trans he)
  rw [hu']
  by_cases hb : b <;> by_cases hd : c
  · rw [ite_eq_left hb, ite_eq_left hd, ite_eq_left hb, ite_eq_left hd]
    exact (mul_le_mul hx' hy' (by positivity) (by positivity)).trans
      (le_mul_of_one_le_left (by positivity) hk)
  · rw [ite_eq_left hb, ite_eq_right hd, ite_eq_left hb, ite_eq_right hd, mul_one, mul_one]
    exact hx'.trans (le_mul_of_one_le_left (by positivity) hk)
  · rw [ite_eq_right hb, ite_eq_left hd, ite_eq_right hb, ite_eq_left hd, one_mul,hz]
    exact mul_le_mul (Real.sqrt_le_sqrt (le_max_right _ _)) hy' (by positivity) (by positivity)
  · rw [ite_eq_right hb, ite_eq_right hd, ite_eq_right hb, ite_eq_right hd,
      mul_one, mul_one, mul_one, hz]
    exact Real.sqrt_le_sqrt (le_max_right _ _)

end GraphClustering.Cycle.Diag
end
