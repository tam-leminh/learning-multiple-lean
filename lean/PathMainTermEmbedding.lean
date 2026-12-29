module

public import PathMatrixControl
public import Mathlib.Data.Nat.Factorial.Basic

/-! Appendix N, Step 5. The fraction of injective assignments of m
vertices. The bounds also apply to m larger than the ambient size. -/

@[expose] public section
noncomputable section
namespace GraphClustering.Path

/-- The factor (n)_m / n^m for labelled simple paths on m vertices. -/
def embeddingFraction (n m : ℕ) : ℝ := (n.descFactorial m : ℝ) / (n : ℝ)^m

theorem embeddingFraction_mem {n : ℕ} (hn : 0 < n) (m : ℕ) :
    embeddingFraction n m ∈ Set.Icc (0:ℝ) 1 := by
  unfold embeddingFraction
  refine ⟨by positivity, (div_le_one (by positivity)).mpr ?_⟩
  exact_mod_cast Nat.descFactorial_le_pow n m

private theorem embeddingFraction_step {n : ℕ} (hn : 0 < n) (m : ℕ) :
    embeddingFraction n m - embeddingFraction n (m+1) ≤ (m:ℝ) / n := by
  have h₁ := embeddingFraction_mem hn m
  have h₂ : (n : ℝ) - m ≤ ((n - m : ℕ) : ℝ) := by
    rcases le_total m n with h|h
    · exact (Nat.cast_sub h).symm.le
    · exact (sub_nonpos.mpr (by exact_mod_cast h)).trans (Nat.cast_nonneg _)
  have h₃ : 0 ≤ (1 : ℝ) - ((n - m : ℕ) : ℝ) / n := by
    apply sub_nonneg.mpr
    exact (div_le_one (by positivity)).mpr (by exact_mod_cast Nat.sub_le n m)
  calc
    _ = embeddingFraction n m * (1 - ((n-m : ℕ) : ℝ) / n) := by
      rw [mul_sub, mul_one, embeddingFraction, embeddingFraction, Nat.descFactorial_succ,
        Nat.cast_mul, pow_succ, div_mul_div_comm, mul_comm ((n.descFactorial m : ℕ) : ℝ)]
    _ ≤ 1 - ((n-m : ℕ) : ℝ) / n := mul_le_of_le_one_left h₃ h₁.2
    _ ≤ _ := by
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ (by positivity)]
      linarith only [h₂]

theorem embeddingFraction_error {n : ℕ} (hn : 0 < n) (m : ℕ) :
    |embeddingFraction n m - 1| ≤ (m : ℝ)^2 / n := by
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (embeddingFraction_mem hn m).2)]
  induction m with
  | zero => simp [embeddingFraction]
  | succ m ih =>
    calc
      _ = 1 - embeddingFraction n m + (embeddingFraction n m - embeddingFraction n (m+1)) :=
        by ring
      _ ≤ (m:ℝ)^2 / n + (m:ℝ) / n := add_le_add ih (embeddingFraction_step hn m)
      _ ≤ _ := by
        rw [← add_div, Nat.cast_succ]
        exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)

end GraphClustering.Path
end
