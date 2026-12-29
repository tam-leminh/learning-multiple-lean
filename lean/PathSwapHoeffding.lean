module

public import DegreeConcentration
public import Mathlib.Algebra.BigOperators.Field

/-! Independent finite variables with a different law and observable at each coordinate. -/

@[expose] public section

namespace GraphClustering.Path
open Finset

variable {n : ℕ} {X : Type*} [Fintype X] {w f : Fin n → X → ℝ}

private theorem coordinate_mean (h1 : ∀ i, ∑ x, w i x = 1)
    (i : Fin n) (F : X → ℝ) :
    ∑ x : Fin n → X, (∏ j, w j (x j)) * F (x i) = ∑ y, w i y * F y := by
  let G (j : Fin n) (y : X) := w j y * (if j = i then F y else 1)
  have hg (x : Fin n → X) : (∏ j, G j (x j)) = (∏ j, w j (x j)) * F (x i) := by
    simp only [G, prod_mul_distrib]
    simp
  simp only [← hg, ← Fintype.prod_sum (κ := fun _ => X) G]
  rw [prod_eq_single i]
  · simp [G]
  · intro j _ hj
    simp [G, hj, h1]
  · simp

private theorem coordinates_mean (h1 : ∀ i, ∑ x, w i x = 1) (f : Fin n → X → ℝ) :
    ∑ x : Fin n → X, (∏ i, w i (x i)) * ((∑ i, f i (x i)) / n) =
      (∑ i, ∑ y, w i y * f i y) / n := by
  simp only [← mul_div_assoc, ← sum_div, mul_sum]
  rw [sum_comm]
  exact congrArg (· / (n : ℝ)) (sum_congr rfl fun i _ => coordinate_mean h1 i (f i))

/-- Finite Hoeffding bound for auxiliary draws or original vertex labels. -/
theorem coordinate_tail [Nonempty X] {t : ℝ} (hw : ∀ i x, 0 ≤ w i x)
    (h1 : ∀ i, ∑ x, w i x = 1) (hf : ∀ i x, |f i x| ≤ 1)
    (hn : 0 < n) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    ∑ x : Fin n → X, (∏ i, w i (x i)) *
        (if t < |(∑ i, f i (x i)) / n - (∑ i, ∑ y, w i y * f i y) / n|
        then (1 : ℝ) else 0) ≤ 2 * Real.exp (-(n * t ^ 2) / 16) := by
  let H (x : Fin n → X) := (∑ i, f i (x i)) / n
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hH (i : Fin n) (x y : Fin n → X) (h : ∀ j, j ≠ i → x j = y j) :
      |H x - H y| ≤ 2 / (n : ℝ) := by
    unfold H
    rw [← sub_div, abs_div, abs_of_pos hn', ← sum_sub_distrib, sum_eq_single i]
    · exact div_le_div_of_nonneg_right ((abs_sub _ _).trans
        ((add_le_add (hf i _) (hf i _)).trans_eq (by norm_num))) hn'.le
    · intro j _ hj
      simp [h j hj]
    · simp
  let a : Fin n → X := fun _ => Classical.arbitrary X
  have hvar : (2 / (n : ℝ))^2 * (∑ _ : Fin n, (1 : ℝ)) ≤ 4 / n := by
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    field_simp
    norm_num
  have hu := finite_tail_opt (p := fun _ => 1) (V := 4) hw h1 a
    (fun i => sub_le_self _ (hw i _)) (by positivity) hH hn (by norm_num) hvar
    (div_le_div_of_nonneg_right (by norm_num) hn'.le) ht ht1
  simpa only [H, coordinates_mean h1, show (4 : ℝ) * 4 = 16 by norm_num] using hu

end GraphClustering.Path
