module

public import PathBasis
public import PathDegreeTail
public import PathMainTermCoordinates

/-! Appendix N, Step 5 of Lean Lemma 18. Degree truncation in the profile
inner products. Truncating either or both candidates restricts the same
degree sum. The interaction parameters and geometric ratio are unchanged. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
open Finset GraphClustering.Degree
namespace GraphClustering.Path

variable {ℓ n : ℕ} {η : Param ℓ} {δ R H B : ℝ} {e f : Candidate}

theorem MainControlled.truncate (he : MainControlled η H B e) (D : ℕ) :
    MainControlled η H B (Basis.truncate D e) := by
  refine ⟨?_, ?_, he.t_le, he.subcritical⟩
  · intro k
    simp only [Basis.truncate]
    split
    · exact he.g_le k
    · rw [abs_zero]
      exact (abs_nonneg _).trans (he.g_le k)
  · intro k
    simp only [Basis.truncate]
    split
    · exact he.h_le k
    · rw [abs_zero]
      exact (abs_nonneg _).trans (he.h_le k)

private theorem truncated_sum (D : ℕ) (p a b : ℕ → ℝ) :
    (∑' k, p k * ((if k ≤ D then a k else 0) * b k)) =
      ∑ k ∈ range (D+1), p k * (a k * b k) := by
  rw [tsum_eq_sum (s := range (D+1))]
  · refine sum_congr rfl fun k hk => ?_
    rw [ite_eq_left (Nat.le_of_lt_succ (mem_range.mp hk))]
  · intro k hk
    rw [ite_eq_right (mt Nat.lt_succ_of_le (mt mem_range.mpr hk)), zero_mul, mul_zero]

theorem diagonalTerm_truncate_left (η : Param ℓ) (D : ℕ) (e f : Candidate) :
    diagonalTerm η (Basis.truncate D e) f =
      ∑ k ∈ range (D+1), mass η k * (e.g k * f.g k) :=
  truncated_sum D (mass η) e.g f.g

theorem endpointTerm_truncate_left (η : Param ℓ) (D : ℕ) (e f : Candidate) :
    endpointTerm η (Basis.truncate D e) f =
      ∑ k ∈ range (D+1), sizeMass η k * (e.h k * f.h k) :=
  truncated_sum D (sizeMass η) e.h f.h

private theorem abs_mul_le_sq {a b : ℝ} (ha : |a| ≤ H) (hb : |b| ≤ H) : |a*b| ≤ H^2 := by
  rw [abs_mul, sq]
  exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

/-- A single exponential moment of each population distribution suffices.
The bound is uniform in the candidates and the common parameter in the box. -/
def truncateConstant (δ R H B : ℝ) : ℝ :=
  H^2 * Real.exp (R * Real.exp 1) +
    R * (H^2 * (Real.exp (R * Real.exp 1) * (R * Real.exp 1) / δ) * (2 * H^2)) / (1-B)

theorem truncateConstant_nonneg (hδ : 0 < δ) (hR : 0 ≤ R) (hB : B < 1) :
    0 ≤ truncateConstant δ R H B := by
  have : 0 < 1 - B := sub_pos.mpr hB
  unfold truncateConstant
  positivity

variable [NeZero ℓ]

theorem endpointTerm_bound (hδ : 0 < δ) (hη : InBox δ R η)
    (he : MainControlled η H B e) (hf : MainControlled η H B f) :
    |endpointTerm η e f| ≤ H^2 := by
  have hs := (sizeMass_hasSum hδ hη).mul_right (H^2)
  rw [one_mul] at hs
  rw [endpointTerm, ← Real.norm_eq_abs]
  refine tsum_of_norm_bounded hs fun k => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sizeMass_nonneg hδ hη k)]
  exact mul_le_mul_of_nonneg_left (abs_mul_le_sq (he.h_le k) (hf.h_le k))
    (sizeMass_nonneg hδ hη k)

/-- Evaluate the path series before comparing the two degree sums. -/
theorem vector_inner_closed (hδ : 0 < δ) (hη : InBox δ R η) (hB : B < 1)
    (he : MainControlled η H B e) (hf : MainControlled η H B f) :
    ⟪vector η e, vector η f⟫ =
      diagonalTerm η e f + mean η * (e.t * f.t) * endpointTerm η e f ^ 2 /
        (1 - cg η * (e.t * f.t)) := by
  rw [vector_inner_expansion hδ hη hB he hf]
  exact congrArg (diagonalTerm η e f + ·) (profilePaths_hasSum (cg_pos hδ hη).le
    (he.subcritical.trans_lt hB) (hf.subcritical.trans_lt hB) _ _).tsum_eq

private theorem diagonal_error (hδ : 0 < δ) (hη : InBox δ R η)
    (he : MainControlled η H B e) (hf : MainControlled η H B f) (hn : 0 < n) :
    |diagonalTerm η (Basis.truncate (degreeCutoff n) e) f - diagonalTerm η e f| ≤
      H^2 * Real.exp (R * Real.exp 1) / n := by
  rw [diagonalTerm_truncate_left, abs_sub_comm]
  have h := weighted_truncation (F := fun k => e.g k * f.g k) hn 1 (sq_nonneg H)
    (fun k => abs_mul_le_sq (he.g_le k) (hf.g_le k)) (fun k => (mass_pos hδ hη k).le)
    (mass_exp hδ hη _)
  simpa only [Nat.cast_one, pow_one, diagonalTerm] using h.2

private theorem endpoint_square_error (hδ : 0 < δ) (hη : InBox δ R η)
    (he : MainControlled η H B e) (hf : MainControlled η H B f) (hn : 0 < n) :
    |endpointTerm η (Basis.truncate (degreeCutoff n) e) f ^ 2 - endpointTerm η e f ^ 2| ≤
      H^2 * (Real.exp (R * Real.exp 1) * (R * Real.exp 1) / δ) / n * (2 * H^2) := by
  rw [sq_sub_sq, abs_mul, mul_comm |(_ + _ : ℝ)|]
  refine mul_le_mul ?_ ?_ (abs_nonneg _) ?_
  · rw [endpointTerm_truncate_left, abs_sub_comm]
    have h := weighted_truncation (F := fun k => e.h k * f.h k) hn 1 (sq_nonneg H)
      (fun k => abs_mul_le_sq (he.h_le k) (hf.h_le k)) (sizeMass_nonneg hδ hη)
      (sizeMass_exp hδ hη _)
    simpa only [Nat.cast_one, pow_one, endpointTerm] using h.2
  · rw [two_mul]
    exact (abs_add_le _ _).trans (add_le_add (endpointTerm_bound hδ hη (he.truncate _) hf)
      (endpointTerm_bound hδ hη he hf))
  · have hR := (hδ.le.trans (hη.rate 0)).trans (hη.rate_le 0)
    positivity

private theorem interaction_bound (hδ : 0 < δ) (hη : InBox δ R η)
    (he : MainControlled η H B e) (hf : MainControlled η H B f) :
    |mean η * (e.t * f.t)| ≤ R ∧ 1 - B ≤ 1 - cg η * (e.t * f.t) := by
  constructor
  · have ht : |e.t * f.t| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_mul he.t_le hf.t_le (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    rw [abs_mul, abs_of_nonneg (mean_pos hδ hη).le]
    refine (mul_le_of_le_one_right (mean_pos hδ hη).le ht).trans ?_
    calc
      _ ≤ ∑ i, η.1 i * R := sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hη.rate_le i) (hδ.le.trans (hη.weight i))
      _ = _ := by rw [← sum_mul, hη.total, one_mul]
  · linarith only [he.subcritical, hf.subcritical,
      mul_nonneg (cg_pos hδ hη).le (sq_nonneg (e.t - f.t))]

/-- The diagonal and endpoint moments incur errors of order 1/n. -/
theorem vector_inner_truncate_left_le_div (hδ : 0 < δ) (hη : InBox δ R η) (hB : B < 1)
    (he : MainControlled η H B e) (hf : MainControlled η H B f) (hn : 0 < n) :
    |⟪vector η (Basis.truncate (degreeCutoff n) e), vector η f⟫ -
      ⟪vector η e, vector η f⟫| ≤ truncateConstant δ R H B / n := by
  have hh := interaction_bound hδ hη he hf
  have hd := (sub_pos.mpr hB).le.trans hh.2
  have hR := (abs_nonneg _).trans hh.1
  rw [vector_inner_closed hδ hη hB (he.truncate _) hf, vector_inner_closed hδ hη hB he hf]
  simp only [show (Basis.truncate (degreeCutoff n) e).t = e.t from rfl]
  rw [add_sub_add_comm, truncateConstant, add_div]
  refine (abs_add_le _ _).trans (add_le_add (diagonal_error hδ hη he hf hn) ?_)
  rw [← sub_div, ← mul_sub, abs_div, abs_mul, abs_of_nonneg hd]
  refine (div_le_div₀ ?_ (mul_le_mul hh.1 (endpoint_square_error hδ hη he hf hn)
    (abs_nonneg _) hR) (sub_pos.mpr hB) hh.2).trans_eq (by ring)
  positivity

/-- Truncating the second candidate has no further effect if the first
candidate already vanishes above the same cutoff. -/
theorem vector_inner_truncate_eq_left (hδ : 0 < δ) (hη : InBox δ R η) (hB : B < 1)
    (he : MainControlled η H B e) (hf : MainControlled η H B f) (D : ℕ) :
    ⟪vector η (Basis.truncate D e), vector η (Basis.truncate D f)⟫ =
      ⟪vector η (Basis.truncate D e), vector η f⟫ := by
  have hd : diagonalTerm η (Basis.truncate D e) (Basis.truncate D f) =
      diagonalTerm η (Basis.truncate D e) f := by
    rw [diagonalTerm_truncate_left, diagonalTerm_truncate_left]
    refine sum_congr rfl fun k hk => ?_
    simp only [Basis.truncate, ite_eq_left (Nat.le_of_lt_succ (mem_range.mp hk))]
  have hj : endpointTerm η (Basis.truncate D e) (Basis.truncate D f) =
      endpointTerm η (Basis.truncate D e) f := by
    rw [endpointTerm_truncate_left, endpointTerm_truncate_left]
    refine sum_congr rfl fun k hk => ?_
    simp only [Basis.truncate, ite_eq_left (Nat.le_of_lt_succ (mem_range.mp hk))]
  rw [vector_inner_closed hδ hη hB (he.truncate D) (hf.truncate D),
    vector_inner_closed hδ hη hB (he.truncate D) hf, hd, hj]
  rfl

theorem vector_inner_truncate_left (hδ : 0 < δ) (hη : InBox δ R η) (hB : B < 1)
    (he : MainControlled η H B e) (hf : MainControlled η H B f) (hn : 0 < n) :
    |⟪vector η (Basis.truncate (degreeCutoff n) e), vector η f⟫ -
      ⟪vector η e, vector η f⟫| ≤ truncateConstant δ R H B * scale n := by
  have hR := (hδ.le.trans (hη.rate 0)).trans (hη.rate_le 0)
  refine (vector_inner_truncate_left_le_div hδ hη hB he hf hn).trans ?_
  rw [div_eq_mul_inv, ← Real.rpow_neg_one, scale]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num))
    (truncateConstant_nonneg hδ hR hB)

theorem vector_inner_truncate_right (hδ : 0 < δ) (hη : InBox δ R η) (hB : B < 1)
    (he : MainControlled η H B e) (hf : MainControlled η H B f) (hn : 0 < n) :
    |⟪vector η e, vector η (Basis.truncate (degreeCutoff n) f)⟫ -
      ⟪vector η e, vector η f⟫| ≤ truncateConstant δ R H B * scale n := by
  rw [real_inner_comm _ (vector η e), real_inner_comm (vector η f) (vector η e)]
  exact vector_inner_truncate_left hδ hη hB hf he hn

theorem vector_inner_truncate_both (hδ : 0 < δ) (hη : InBox δ R η) (hB : B < 1)
    (he : MainControlled η H B e) (hf : MainControlled η H B f) (hn : 0 < n) :
    |⟪vector η (Basis.truncate (degreeCutoff n) e), vector η (Basis.truncate (degreeCutoff n) f)⟫ -
      ⟪vector η e, vector η f⟫| ≤ truncateConstant δ R H B * scale n := by
  rw [vector_inner_truncate_eq_left hδ hη hB he hf]
  exact vector_inner_truncate_left hδ hη hB he hf hn

end GraphClustering.Path
end

