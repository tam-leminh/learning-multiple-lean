module

public import PathMainTermEmbedding
public import Mathlib.Analysis.SpecificLimits.Normed

/-! Control of the omitted path lengths and of the embedding and endpoint
errors after summation. None of the bounds grow with the cutoff. -/

@[expose] public section
noncomputable section
open Finset
namespace GraphClustering.Path

variable {n L : ℕ} {A B C : ℝ}

/-- Summable majorant for the two extra factors of the number of vertices. -/
def lengthCost (B : ℝ) := ∑' j : ℕ, ((j:ℝ)+2)^2 * B^j

private theorem lengthCost_summable (hB₀ : 0 ≤ B) (hB : B < 1) :
    Summable (fun j : ℕ => ((j:ℝ)+2)^2 * B^j) := by
  have h : ‖B‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hB₀]
  have hs := summable_pow_mul_geometric_of_norm_lt_one 2 h
  have ht := summable_pow_mul_geometric_of_norm_lt_one 1 h
  have hu := summable_pow_mul_geometric_of_norm_lt_one 0 h
  refine ((hs.add (ht.mul_left 4)).add (hu.mul_left 4)).congr fun j => ?_
  ring

theorem lengthCost_nonneg (hB₀ : 0 ≤ B) : 0 ≤ lengthCost B :=
  tsum_nonneg fun _ => by positivity

private theorem inverse_le_path_scale {n : ℕ} (hn : 0 < n) : (n:ℝ)⁻¹ ≤ scale n := by
  rw [← Real.rpow_neg_one, scale]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num)

private theorem path_tail {a : ℕ → ℝ} (hB₀ : 0 ≤ B) (hB : B < 1)
    (ha : ∀ j, |a j| ≤ A * B^j) (L : ℕ) :
    |(∑ j ∈ range L, a j) - ∑' j, a j| ≤ A / (1-B) * B^L := by
  have hgeo := hasSum_geometric_of_lt_one hB₀ hB
  have hs : Summable a := Summable.of_norm_bounded (hgeo.mul_left A).summable
    (fun j => by rw [Real.norm_eq_abs]; exact ha j)
  rw [← hs.sum_add_tsum_nat_add L, ← sub_sub, sub_self, zero_sub, abs_neg, ← Real.norm_eq_abs]
  rw [div_eq_mul_inv]
  refine tsum_of_norm_bounded ((hgeo.mul_left A).mul_right (B^L)) fun j => ?_
  rw [Real.norm_eq_abs, mul_assoc, ← pow_add]
  exact ha (j+L)

private theorem path_point_error {a p : ℝ} {j : ℕ}
    (hn : 0 < n) (hB₀ : 0 ≤ B) (hB : B < 1) (hC : 0 ≤ C)
    (ha : |a| ≤ A * B ^ j)
    (hp : |p - embeddingFraction n (j+2) * a| ≤ C * ((j:ℝ)+2) * B^(j+1) / n) :
    |p - a| ≤ (C + A) * (((j:ℝ)+2)^2 * B^j) / n := by
  have he := embeddingFraction_error hn (j+2)
  push_cast at he
  have he' : |(embeddingFraction n (j+2) - 1) * a| ≤
      ((j:ℝ)+2)^2 / n * (A * B^j) := by
    rw [abs_mul]
    exact mul_le_mul he ha (abs_nonneg _) (by positivity)
  have hj : (j:ℝ)+2 ≤ ((j:ℝ)+2)^2 := le_self_pow₀ (by linarith) (by decide)
  have hp' : |p - embeddingFraction n (j+2) * a| ≤ C * ((j:ℝ)+2)^2 * B^j / n :=
    hp.trans <| div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hj hC)
      (pow_le_pow_of_le_one hB₀ hB.le (Nat.le_succ j)) (by positivity)
        (by positivity)) (by positivity)
  rw [show p - a = (p - embeddingFraction n (j+2) * a) +
      (embeddingFraction n (j+2) - 1) * a by ring]
  exact (abs_add_le _ _).trans ((add_le_add hp' he').trans_eq (by ring))

/-- Keep the separate orders of the two deterministic errors. The
endpoint and embedding corrections cost 1/n, and the omitted tail B^L. -/
theorem main_geometric_bound (hn : 0 < n) (hA : 0 ≤ A) (hB₀ : 0 ≤ B)
    (hB : B < 1) (hC : 0 ≤ C) {d d₀ : ℝ} {a p : ℕ → ℝ}
    (ha : ∀ j, |a j| ≤ A * B^j) (hd : |d - d₀| ≤ C / n)
    (hp : ∀ j ∈ range L, |p j - embeddingFraction n (j+2) * a j| ≤
      C * ((j:ℝ)+2) * B^(j+1) / n) :
    |d + (∑ j ∈ range L, p j) - (d₀ + ∑' j, a j)| ≤
      (C + (C + A) * lengthCost B) / n + A / (1-B) * B^L := by
  have hsum : (∑ j ∈ range L, ((j:ℝ)+2)^2 * B^j) ≤ lengthCost B :=
    (lengthCost_summable hB₀ hB).sum_le_tsum _ (fun _ _ => by positivity)
  have hp' : |(∑ j ∈ range L, p j) - ∑ j ∈ range L, a j| ≤
      (C + A) * lengthCost B / n := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans
      ((sum_le_sum (fun j hj => path_point_error hn hB₀ hB hC (ha j) (hp j hj))).trans ?_)
    rw [← sum_div, ← mul_sum]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum (by positivity))
      (by positivity)
  rw [show d + (∑ j ∈ range L, p j) - (d₀ + ∑' j, a j) =
    (d - d₀ + ((∑ j ∈ range L, p j) - ∑ j ∈ range L, a j)) +
      ((∑ j ∈ range L, a j) - ∑' j, a j) by ring, add_div]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hd hp'))
    (path_tail hB₀ hB ha L))

theorem geometric_bound_to_scale (hn : 0 < n) (hA : 0 ≤ A) (hB₀ : 0 ≤ B)
    (hB : B < 1) (hC : 0 ≤ C) (hcut : (n : ℝ) * B ^ (3 * L) ≤ 1) :
    (C + (C + A) * lengthCost B) / n + A / (1-B) * B^L ≤
      (C + (C + A) * lengthCost B + A / (1-B)) * scale n := by
  rw [add_mul _ _ (scale n), div_eq_mul_inv]
  exact add_le_add (mul_le_mul_of_nonneg_left (inverse_le_path_scale hn)
    (add_nonneg hC (mul_nonneg (add_nonneg hC hA) (lengthCost_nonneg hB₀))))
    (mul_le_mul_of_nonneg_left (cutoff_rate hn hB₀ hcut) (div_nonneg hA (sub_nonneg.mpr hB.le)))

end GraphClustering.Path
end
