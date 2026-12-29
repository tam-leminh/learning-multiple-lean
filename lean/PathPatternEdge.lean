module

public import PathMatrixEdge

/-! Lemma 18, Step 3. The factors at a single edge of a walk pattern.
Single traversals use the signed conditional mean. Multiple traversals
retain the interaction in the bound until the signs have been averaged. -/

@[expose] public section
noncomputable section
open GraphClustering.Degree
namespace GraphClustering.Path.Pattern

variable {p u t c : ℝ} {l : ℕ}

/-- u is the signed interaction, p is the rate before the sign correction. -/
theorem single_edge (hp : 0 ≤ p) (hu : |u| ≤ t) {w : ℝ} (hw : |w| ≤ t) :
    |∑ a : Bool, coin (p * (1+u)) a * (w * (bit a - p))| ≤ p*t^2 := by
  have he : (∑ a : Bool, coin (p * (1+u)) a * (w * (bit a - p))) = p * (u*w) := by
    simp [coin, bit]
    ring
  rw [he, abs_mul, abs_of_nonneg hp, abs_mul, sq]
  exact mul_le_mul_of_nonneg_left (mul_le_mul hu hw (abs_nonneg _) ((abs_nonneg _).trans hu)) hp

/-- The relative correction c is of order 1/n since 1+u is bounded below. -/
theorem repeated_edge (hp : 0 ≤ p) (hp1 : p ≤ 1) (hu : 0 ≤ 1+u)
    (hr : p * (1+u) ≤ 1) (hc : p ≤ (1+u)*c) (hl : 2 ≤ l)
    {w : ℝ} (hw : |w| ≤ t^2) :
    (∑ a : Bool, coin (p * (1+u)) a * |w * (bit a - p)^l|) ≤
      p*t^2 * (1+c) * (1+u) := by
  have ha := sub_nonneg.mpr hp1
  have hb : |w * (1-p)^l| ≤ t^2 := by
    rw [abs_mul, abs_pow, abs_of_nonneg ha]
    exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ ha (by linarith))).trans hw
  have hf : |w * (0-p)^l| ≤ t^2 * p^2 := by
    rw [abs_mul, abs_pow, zero_sub, abs_neg, abs_of_nonneg hp]
    exact mul_le_mul hw (pow_le_pow_of_le_one hp hp1 hl) (by positivity) (sq_nonneg _)
  have h1 := mul_le_mul_of_nonneg_left hb (mul_nonneg hp hu)
  have h2 := mul_le_mul_of_nonneg_left hf (sub_nonneg.mpr hr)
  have h3 := mul_le_of_le_one_left (show 0 ≤ t^2*p^2 by positivity)
    (show 1-p*(1+u) ≤ 1 by linarith [mul_nonneg hp hu])
  have h4 := mul_le_mul_of_nonneg_left hc (show 0 ≤ p*t^2 by positivity)
  simp only [Fintype.sum_bool, coin, bit, ite_true, Bool.false_eq_true, ite_false]
  linarith only [h1,h2,h3,h4]

/-- Marked edges can occur both as traversals and as added edges in (42).
The indicator of an added edge may also occur on its own. -/
theorem marked_edge (hp : 0 ≤ p) (hp1 : p ≤ 1) (hu : 0 ≤ 1+u) (hu1 : u ≤ 1)
    (hr : p * (1+u) ≤ 1) (hc : 3 ≤ t^2*c)
    {F : Bool → ℝ} (hF : ∀ a, |F a| ≤ 1) (hl : 1 ≤ l ∨ F false = 0) :
    (∑ a : Bool, coin (p * (1+u)) a * |F a * (bit a - p)^l|) ≤ p*t^2*c := by
  have ha := sub_nonneg.mpr hp1
  have hb : |F true * (1-p)^l| ≤ 1 := by
    rw [abs_mul, abs_pow, abs_of_nonneg ha]
    exact (mul_le_of_le_one_left (pow_nonneg ha l) (hF true)).trans (pow_le_one₀ ha (by linarith))
  have hf : |F false * (0-p)^l| ≤ p := by
    rcases hl with h|h
    · rw [abs_mul, abs_pow, zero_sub, abs_neg, abs_of_nonneg hp]
      exact (mul_le_of_le_one_left (pow_nonneg hp l) (hF false)).trans
        (by simpa using pow_le_pow_of_le_one hp hp1 h)
    · simpa [h] using hp
  have h1 := mul_le_mul_of_nonneg_left hb (mul_nonneg hp hu)
  have h2 := mul_le_mul_of_nonneg_left hf (sub_nonneg.mpr hr)
  have h3 := mul_le_of_le_one_left hp (show 1-p*(1+u) ≤ 1 by linarith [mul_nonneg hp hu])
  simp only [Fintype.sum_bool, coin, bit, ite_true, Bool.false_eq_true, ite_false]
  linarith only [h1,h2,h3,mul_le_mul_of_nonneg_left hu1 hp,mul_le_mul_of_nonneg_left hc hp]

end GraphClustering.Path.Pattern
end
