module

public import PathColorUniform
public import PathBasis
public import Mathlib.Analysis.Matrix.Normed

/-! Stability of the raw and normalized path matrices under color coding. -/

@[expose] public section
noncomputable section
open Finset Matrix Real Filter
open scoped Classical Matrix.Norms.Frobenius
namespace GraphClustering.Path.Approx

variable {n L R : ℕ} {A B : Mat n} {δ ε : ℝ} {d : Data n} {C : Color.Draws n L R}
  {e : Candidate}


/-- The error controlled simultaneously for all interaction values by the color experiments. -/
def Accurate (d : Data n) (C : Color.Draws n L R) : Prop :=
  ∀ t : ℝ, |t| ≤ 1 → Color.pathError d C t ≤ ((n : ℝ)^4)⁻¹

/-- Formula (37) using the average of the sampled colorful paths. -/
def raw (d : Data n) (C : Color.Draws n L R) (e : Candidate) : Mat n :=
  Matrix.of fun v w =>
    (if v = w then e.g (degree d v) else 0) +
      e.h (degree d v) * Color.approximate d C e.t v w * e.h (degree d w)

theorem raw_symm (d : Data n) (C : Color.Draws n L R) (e : Candidate) :
    (raw d C e).IsSymm := by
  ext v w
  by_cases hv : v = w
  · subst v
    rfl
  simp only [transpose_apply, raw, of_apply, ite_eq_right hv, ite_eq_right (Ne.symm hv),
    Color.approximate, Color.matrixMean_symm (centered_symm d) _ v w]
  ring

theorem norm_eq (A : Mat n) : ‖A‖ = √(∑ i, ∑ j, A i j ^ 2) := by
  rw [frobenius_norm_def, sqrt_eq_rpow]
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]

theorem norm_trace (h : A.IsSymm) : ‖A‖ = √((A ^ 2).trace) := by
  rw [norm_eq, trace_sq A h]

theorem raw_error (h : Accurate d C) (he : Basis.Bounded 1 4 e) :
    ‖raw d C e - Path.raw d L e‖ ≤ 16 * ((n : ℝ)^4)⁻¹ := by
  let f (v w : Fin n) := Color.approximate d C e.t v w - paths d L e.t v w
  have hh (v w : Fin n) :
      |(raw d C e - Path.raw d L e) v w| ≤ 16 * |f v w| := by
    have heq : (raw d C e - Path.raw d L e) v w = e.h (degree d v) * e.h (degree d w) * f v w := by
      simp only [Matrix.sub_apply, raw, of_apply, raw_entry, f]
      ring
    rw [heq, abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul (he.h _) (he.h _) (abs_nonneg _)
      (by norm_num)).trans (by norm_num)) (abs_nonneg _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h _ he.t) (by norm_num : (0:ℝ) ≤ 16))
  rw [norm_eq, Color.pathError, ← sqrt_sq (by norm_num : (0:ℝ) ≤ 16), ← sqrt_mul (sq_nonneg _),
    Color.sqNorm, mul_sum]
  refine sqrt_le_sqrt (sum_le_sum fun v _ => ?_)
  rw [mul_sum]
  refine sum_le_sum fun w _ => ?_
  simpa only [mul_pow, sq_abs, f] using pow_le_pow_left₀ (abs_nonneg _) (hh v w) 2

theorem norm_factor (hn : 1 ≤ (n:ℝ)) (h : A.IsSymm) : ‖A‖ = √(Z A) * √n := by
  have hp : (0:ℝ) < n := zero_lt_one.trans_le hn
  rw [norm_trace h, ← sqrt_mul (Z_nonneg h), Z, div_mul_cancel₀ _ hp.ne']

theorem normalized_cancel (h : 0 < Z A) : √(Z A) • normalized A = A := by
  rw [normalized, smul_smul, mul_inv_cancel₀ (sqrt_pos_of_pos h).ne', one_smul]

theorem normalized_norm (h : A.IsSymm) (hz : 0 < Z A) : ‖normalized A‖ = √n := by
  rw [norm_trace (normalized_symm h), normalized_trace hz]

/-- The same positive normalization remains available after approximation.
The estimate holds in Frobenius norm without a factor depending on dimension. -/
theorem normalized_error (hn : 1 ≤ (n:ℝ)) (hA : A.IsSymm) (hB : B.IsSymm)
    (hδ : 0 < δ) (hz : δ ≤ √(Z A)) (h : ‖B - A‖ ≤ ε) (hs : ε < δ) :
    0 < Z B ∧ ‖normalized B - normalized A‖ ≤ 2 * ε / δ := by
  have ha : 0 < Z A := sqrt_pos.mp (hδ.trans_le hz)
  have hu : |√(Z B) * √n - √(Z A) * √n| ≤ ε := by
    rw [← norm_factor hn hA, ← norm_factor hn hB]
    exact (abs_norm_sub_norm_le B A).trans h
  have hb : 0 < Z B := by
    have hl := hz.trans (le_mul_of_one_le_right (sqrt_nonneg _) (one_le_sqrt.mpr hn))
    by_contra! hh
    rw [sqrt_eq_zero_of_nonpos hh, zero_mul] at hu
    linarith only [hs, hl, (abs_le.mp hu).1]
  refine ⟨hb, (le_div_iff₀ hδ).mpr ?_⟩
  rw [mul_comm]
  refine (mul_le_mul_of_nonneg_right hz (norm_nonneg _)).trans ?_
  have he : √(Z A) • (normalized B - normalized A) =
      (B - A) - (√(Z B) - √(Z A)) • normalized B := by
    rw [smul_sub, sub_smul, normalized_cancel ha, normalized_cancel hb]
    abel
  rw [← Real.norm_of_nonneg (sqrt_nonneg (Z A)), ← norm_smul, he, two_mul]
  refine (norm_sub_le _ _).trans (add_le_add h ?_)
  rw [norm_smul, Real.norm_eq_abs, normalized_norm hB hb, ← abs_of_nonneg (sqrt_nonneg n),
    ← abs_mul, sub_mul]
  exact hu

end GraphClustering.Path.Approx
end
