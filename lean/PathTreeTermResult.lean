module

public import PathTreeTerm

/-! The complete deterministic tree contribution in (46), with the
diagonal degree statistic under the joint graph law. -/

@[expose] public section
noncomputable section
open Finset GraphClustering.Degree GraphClustering.LocalLaw
open scoped Classical RealInnerProductSpace
namespace GraphClustering.Path.Tree
open Endpoint

variable {ℓ n L : ℕ} [NeZero ℓ] {η : Param ℓ} {δ R H B τ : ℝ} {e f : Candidate}

def diagonalCost (R H : ℝ) := (1+H^2) * |∑' k, biasConst R k|

def treeDiagonal (η : Param ℓ) (e f : Candidate) (n : ℕ) (τ : ℝ) : ℝ :=
  jointAvg (n := n) η τ (degreeAverage false fun k => e.g k * f.g k)

theorem treeDiagonal_error (hδ : 0 < δ) (hη : InBox δ R η)
    (he : MainControlled η H B e) (hf : MainControlled η H B f)
    (τ : ℝ) (hn : 0 < n) (hR : R ≤ (n:ℝ)) :
    |treeDiagonal η e f n τ - diagonalTerm η e f| ≤ diagonalCost R H / n := by
  let F (k : ℕ) := e.g k * f.g k / (1+H^2)
  have h : 0 < 1+H^2 := by positivity
  have hF (k : ℕ) : |F k| ≤ 1 := by
    unfold F
    rw [abs_div,abs_of_pos h,div_le_one h,abs_mul]
    have hh := mul_le_mul (he.g_le k) (hf.g_le k) (abs_nonneg _) ((abs_nonneg _).trans (he.g_le k))
    linarith
  have hs := degreeAverage_unsigned_mean hδ hη τ hn hR hF
  have hx : jointAvg (n := n) η τ (degreeAverage false F) = treeDiagonal η e f n τ / (1+H^2) := by
    simp only [treeDiagonal,jointAvg,edgeAvg,degreeAverage,F,Bool.false_eq_true,
      ite_false,one_mul,← sum_div,← mul_div_assoc]
    simp only [div_right_comm _ (1+H^2) (n:ℝ)]
  have hy : (∑' k, mass η k * F k) = diagonalTerm η e f / (1+H^2) := by
    simp only [F,diagonalTerm,← mul_div_assoc, tsum_div_const]
  rw [hx,hy,← sub_div,abs_div,abs_of_pos h,div_le_iff₀ h] at hs
  refine hs.trans ?_
  rw [diagonalCost,mul_comm (1+H^2),← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (le_abs_self _) (Nat.cast_nonneg _)) h.le

theorem tree_contribution (hδ : 0 < δ) (hη : InBox δ R η)
    (hB : 0 < B) (hB₁ : B < 1) (he : MainControlled η H B e) (hf : MainControlled η H B f)
    (ht : |τ| ≤ 1) (hn : cap δ R ≤ n) (hL : L+1 ≤ n)
    (hcut : (n:ℝ)*B^(3*L) ≤ 1) (trace : Bool) (hτ : trace = false → f.t = τ) :
    |treeDiagonal η e f n τ + (∑ j ∈ range L, treeLength η e f n τ trace j) -
      ⟪vector η e, vector η f⟫| ≤
      mainConstant R H B (treeCost δ R H B (diagonalCost R H)) * scale n :=
  tree_approx hδ hη hB hB₁ he hf ht hn hL hcut trace hτ
    (by unfold diagonalCost; positivity)
    (treeDiagonal_error hδ hη he hf τ (by omega) ((le_max_right _ _).trans hn))

end GraphClustering.Path.Tree
end

