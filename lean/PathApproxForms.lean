module

public import PathApproxNorm
public import CycleMeanTrace
public import PathMatrixTransfer

/-! Perturbation bounds for the traces and signal forms entering the cycle comparison. -/

@[expose] public section
noncomputable section
open Finset Matrix Real Filter
open scoped Classical Matrix.Norms.Frobenius
namespace GraphClustering.Path.Approx

variable {n p L R : ℕ} {A B A' B' : Mat n} {δ ε K ν : ℝ} {x : Vec n} {u : Vec p}


structure Near (A B : Mat n) (ε : ℝ) : Prop where
  left : A.IsSymm
  right : B.IsSymm
  norm_left : ‖A‖ = √n
  norm_right : ‖B‖ = √n
  error : ‖B - A‖ ≤ ε

def tolerance (n : ℕ) (δ : ℝ) := 32 * ((n : ℝ)^4)⁻¹ / δ

theorem near_of_accurate {d : Data n} {C : Color.Draws n L R} {e : Candidate}
    (hn : 1 ≤ (n:ℝ)) (hδ : 0 < δ) (hs : 16 * ((n:ℝ)^4)⁻¹ < δ)
    (h : Accurate d C) (he : Basis.Bounded 1 4 e) (hz : δ ≤ √(Z (Path.raw d L e))) :
    0 < Z (raw d C e) ∧
      Near (normalized (Path.raw d L e)) (normalized (raw d C e)) (tolerance n δ) := by
  have ha := Path.raw_symm d L e
  have hb := raw_symm d C e
  have ⟨hp, hu⟩ := normalized_error hn ha hb hδ hz (raw_error h he) hs
  refine ⟨hp, normalized_symm ha, normalized_symm hb,
    normalized_norm ha (sqrt_pos.mp (hδ.trans_le hz)), normalized_norm hb hp, ?_⟩
  exact hu.trans_eq (by unfold tolerance; ring)

theorem sqrt_le_nat (hn : 1 ≤ (n:ℝ)) : √n ≤ (n:ℝ) :=
  sqrt_le_iff.mpr ⟨Nat.cast_nonneg _, by nlinarith only [hn]⟩

theorem Near.mixed (h : Near A B ε) (h' : Near A' B' ε) (hn : 1 ≤ (n:ℝ)) :
    |innerTrace B B' - innerTrace A A'| ≤ 2 * ε := by
  have he : 0 ≤ ε := (norm_nonneg _).trans h.error
  have hh : |((B - A) * B').trace| ≤ ε * (n:ℝ) := by
    rw [← Real.norm_eq_abs]
    exact (norm_trace_mul_le_frobenius_norm _ _).trans
      (mul_le_mul h.error (h'.norm_right.le.trans (sqrt_le_nat hn)) (norm_nonneg _) he)
  have hh' : |(A * (B' - A')).trace| ≤ (n:ℝ) * ε := by
    rw [← Real.norm_eq_abs]
    exact (norm_trace_mul_le_frobenius_norm _ _).trans
      (mul_le_mul (h.norm_left.le.trans (sqrt_le_nat hn)) h'.error (norm_nonneg _) (Nat.cast_nonneg _))
  rw [innerTrace, innerTrace, ← sub_div, abs_div, abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n),
    div_le_iff₀ (zero_lt_one.trans_le hn)]
  rw [sub_mul, trace_sub] at hh
  rw [mul_sub, trace_sub] at hh'
  exact (abs_sub_le _ _ _).trans ((add_le_add hh hh').trans_eq (by ring))

theorem trace_fourth (h : A.IsSymm) : (A^4).trace = ‖A^2‖^2 := by
  have hh : 0 ≤ ((A^2)^2).trace := by
    rw [trace_sq _ (h.pow 2)]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  rw [norm_trace (h.pow 2), sq_sqrt hh, ← pow_mul]

theorem Near.fourth (h : Near A B ε) (hn : 1 ≤ (n:ℝ)) :
    |(B^4).trace - (A^4).trace| ≤ 4 * (n:ℝ)^2 * ε := by
  have he : 0 ≤ ε := (norm_nonneg _).trans h.error
  have hsq (T : Mat n) (hT : ‖T‖ = √n) : ‖T^2‖ ≤ (n:ℝ) := by
    rw [sq]
    exact (norm_mul_le _ _).trans_eq (by rw [hT, mul_self_sqrt (Nat.cast_nonneg _)])
  have hu : ‖B^2 - A^2‖ ≤ ε * n + n * ε := by
    rw [show B^2 - A^2 = (B - A) * B + A * (B - A) by rw [sq, sq, sub_mul, mul_sub]; abel]
    exact norm_add_le_of_le ((norm_mul_le _ _).trans
      (mul_le_mul h.error (h.norm_right.le.trans (sqrt_le_nat hn)) (norm_nonneg _) he))
      ((norm_mul_le _ _).trans (mul_le_mul (h.norm_left.le.trans (sqrt_le_nat hn)) h.error
        (norm_nonneg _) (Nat.cast_nonneg _)))
  rw [trace_fourth h.right, trace_fourth h.left, sq_sub_sq, abs_mul,
    abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  refine (mul_le_mul (add_le_add (hsq B h.norm_right) (hsq A h.norm_left))
    ((abs_norm_sub_norm_le _ _).trans hu) (abs_nonneg _) (by positivity)).trans_eq ?_
  ring

theorem length_col (x : Vec n) : length x = ‖replicateCol Unit x‖ := by
  simp only [length, dotProduct, frobenius_norm_def, Real.norm_eq_abs, Real.rpow_two, sq_abs,
    Fintype.sum_unique, replicateCol_apply, sqrt_eq_rpow]
  simp only [sq]

theorem dot_bound (x y : Vec n) : |x ⬝ᵥ y| ≤ length x * length y := by
  unfold length dotProduct
  rw [← sqrt_mul (sum_nonneg fun _ _ => mul_self_nonneg _)]
  apply le_sqrt_of_sq_le
  rw [sq_abs]
  simpa only [sq] using sum_mul_sq_le_sq_mul_sq univ x y

theorem Near.mulVec (h : Near A B ε) (hx : length x ≤ K) :
    length ((B - A) *ᵥ x) ≤ ε * K := by
  rw [length_col, replicateCol_mulVec]
  rw [length_col] at hx
  exact (frobenius_norm_mul _ _).trans
    (mul_le_mul h.error hx (norm_nonneg _) ((norm_nonneg _).trans h.error))

theorem Near.length_sub (h : Near A B ε) (hx : length x ≤ K) :
    |length (B *ᵥ x) - length (A *ᵥ x)| ≤ ε * K := by
  refine le_trans ?_ (h.mulVec hx)
  rw [length_col, length_col, length_col, sub_mulVec]
  exact abs_norm_sub_norm_le _ _

theorem Near.form (h : Near A B ε) (hx : length x ≤ K) :
    |Path.form B x - Path.form A x| ≤ K * (ε * K) := by
  rw [Path.form, Path.form, ← dotProduct_sub, ← sub_mulVec]
  exact (dot_bound _ _).trans (mul_le_mul hx (h.mulVec hx) (sqrt_nonneg _)
    ((sqrt_nonneg _).trans hx))

theorem Near.signal (h : Near A B ε) (hx : length x ≤ K) (hu : length u ≤ K)
    (hν : 0 ≤ ν) (hv : ν ≤ K) :
    |Cycle.signal B ν x u - Cycle.signal A ν x u| ≤ ε * K^5 := by
  have hk := hν.trans hv
  have he := (norm_nonneg _).trans h.error
  have hd : |u ⬝ᵥ u| ≤ K * K :=
    (dot_bound _ _).trans (mul_le_mul hu hu (sqrt_nonneg _) hk)
  rw [Cycle.signal, Cycle.signal, ← sub_mul, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg hν]
  exact (mul_le_mul (mul_le_mul hv (h.form hx) (abs_nonneg _) hk) hd
    (abs_nonneg _) (by positivity)).trans_eq (by ring)

/-- Finite inequalities allowing one additional unit in the common diagram constant. -/
structure Small (n : ℕ) (δ K : ℝ) : Prop where
  size : 1 ≤ (n : ℝ)
  log : 1 ≤ Real.log n
  raw : 16 * ((n:ℝ)^4)⁻¹ < δ
  mixed : 2 * tolerance n δ ≤ scale n
  signal : tolerance n δ * K^5 ≤ scale n
  fourth : 4 * (n:ℝ)^2 * tolerance n δ ≤ n
  length : tolerance n δ * K ≤ Real.log n

theorem small_eventually (hδ : 0 < δ) (K : ℝ) :
    ∀ᶠ n : ℕ in atTop, Small n δ K := by
  have h (a : ℝ) : ∀ᶠ n : ℕ in atTop,
      a * (n:ℝ)^2 * tolerance n δ ≤ (n:ℝ)⁻¹ := by
    filter_upwards [eventually_gt_atTop 0,
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (32 * a / δ))] with n hn ht
    have hp : 0 < (n:ℝ) := by positivity
    have hu := (div_le_iff₀ hδ).mp ht
    unfold tolerance
    field_simp
    linarith only [hu]
  have ha : ∀ᶠ n : ℕ in atTop, 16 * ((n:ℝ)^4)⁻¹ < δ := by
    filter_upwards [eventually_ge_atTop 1,
      tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (16 / δ))] with n hn ht
    have hp : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    rw [← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
    exact ((div_lt_iff₀ hδ).mp (ht.trans_le (le_self_pow₀ hp (by decide : 4 ≠ 0)))).trans_eq
      (mul_comm _ _)
  filter_upwards [eventually_ge_atTop 1, ha, h 4, h 2, h (K^5), h K,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 1)] with n hn he hf hm hs hl hg
  have hp : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hi : (n:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp
  have hi' : (n:ℝ)⁻¹ ≤ scale n := by
    rw [scale, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hp (by norm_num)
  have hb (a : ℝ) (ha' : a * (n:ℝ)^2 * tolerance n δ ≤ (n:ℝ)⁻¹) :
      a * tolerance n δ ≤ (n:ℝ)⁻¹ := by
    by_cases hu : 0 ≤ a
    · exact (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hu (one_le_pow₀ hp))
        (by unfold tolerance; positivity)).trans ha'
    exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hu)
      (by unfold tolerance; positivity)).trans (by positivity)
  exact ⟨hp, hg, he, (hb 2 hm).trans hi',
    (mul_comm _ _).le.trans ((hb _ hs).trans hi'), hf.trans (hi.trans hp),
    (mul_comm _ _).le.trans ((hb _ hl).trans (hi.trans hg))⟩

end GraphClustering.Path.Approx
end
