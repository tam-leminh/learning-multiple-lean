module

public import CycleDiag

/-! Appendix P, Step 4. Sum the residual bounds over choices of nonempty
sets of traces. Each successive pair of cardinalities costs another
factor x. The complementary Gaussian moment may have either sign. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
namespace GraphClustering.Cycle.Diag
open Finset

private theorem paired_geometric {x : ℝ} (hx : 0 ≤ x) (hs : x ≤ 1/2) (n : ℕ) :
    (∑ j ∈ range n, 2 * x^((j+2)/2)) ≤ 8*x := by
  induction n using Nat.twoStepInduction with
  | zero => simp; positivity
  | one => norm_num; linarith
  | more n ih _ =>
    rw [Nat.add_comm n 2, sum_range_add]
    have he (j : ℕ) : 2 * x^((2+j+2)/2) = x * (2 * x^((j+2)/2)) := by
      rw [show (2+j+2)/2 = (j+2)/2 + 1 by omega, pow_succ]
      ring
    simp only [he]
    have htwo : (∑ j ∈ range 2, 2 * x^((j+2)/2)) = 4*x := by
      norm_num [sum_range_succ]
      ring
    rw [htwo, ← mul_sum]
    exact (add_le_add_right (mul_le_mul_of_nonneg_left ih hx) _).trans
      (by nlinarith [mul_le_mul_of_nonneg_right hs hx])

/-- Group by size minus one. At size j+1 the upper bound h^(j+1)
for the binomial coefficient cancels the same power in the hypothesis. -/
theorem subsets_bound {h : ℕ} (hh : 1 ≤ h) {x : ℝ} (hx : 0 ≤ x) (hs : x ≤ 1/2)
    (w : Finset (Fin h) → ℝ)
    (hw : ∀ S, S.Nonempty → (h:ℝ)^S.card * |w S| ≤ 2 * x^((S.card + 1)/2)) :
    (∑ S ∈ (univ : Finset (Fin h)).powerset.erase ∅, |w S|) ≤ 8*x := by
  let U := (univ : Finset (Fin h)).powerset.erase ∅
  have hne (S) (hS : S ∈ U) : S.Nonempty :=
    ne_empty_iff_nonempty.mp (mem_erase.mp hS).1
  have hm (S) (_ : S ∈ U) : S.card - 1 ∈ range h := by
    have hi : S.card ≤ h := (card_le_univ S).trans_eq (Fintype.card_fin h)
    exact mem_range.mpr (by omega)
  rw [← sum_fiberwise_of_maps_to (g := fun S => S.card - 1) hm]
  refine le_trans (sum_le_sum ?_) (paired_geometric hx hs h)
  intro j _
  let T := U.filter fun S => S.card - 1 = j
  have hc (S) (hS : S ∈ T) : S.card = j+1 := by
    obtain ⟨ha,hb⟩ := mem_filter.mp hS
    have := card_pos.mpr (hne S ha)
    omega
  have hT : T ⊆ powersetCard (j+1) univ :=
    fun S hS => mem_powersetCard.mpr ⟨subset_univ _,hc S hS⟩
  have ht : (T.card:ℝ) ≤ (h:ℝ)^(j+1) := by
    have hb := card_le_card hT
    rw [card_powersetCard, card_univ, Fintype.card_fin] at hb
    exact_mod_cast hb.trans (Nat.choose_le_pow h (j+1))
  have hh' : 0 < (h:ℝ) := by exact_mod_cast hh
  apply le_of_mul_le_mul_left _ (pow_pos hh' (j+1))
  rw [mul_sum]
  calc
    _ ≤ ∑ _ ∈ T, 2 * x^((j+2)/2) := by
      refine sum_le_sum fun S hS => ?_
      simpa only [hc S hS] using hw S (hne S (mem_filter.mp hS).1)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right ht (by positivity)

/-- Allow an additional uniformly bounded weight for the other traces. -/
theorem subsets_weighted {h : ℕ} (hh : 1 ≤ h) {x : ℝ} (hx : 0 ≤ x) (hs : x ≤ 1/2)
    (w : Finset (Fin h) → ℝ)
    (hw : ∀ S, S.Nonempty → (h:ℝ)^S.card * |w S| ≤ 2 * x^((S.card + 1)/2))
    {B : ℝ} (hB : 0 ≤ B) (weight : Finset (Fin h) → ℝ)
    (hweight : ∀ S, S.Nonempty → |weight S| ≤ B) :
    |∑ S ∈ (univ : Finset (Fin h)).powerset.erase ∅, w S * weight S| ≤ 8*x*B := by
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (subsets_bound hh hx hs w hw) hB))
  rw [sum_mul]
  refine sum_le_sum fun S hS => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left
    (hweight S (ne_empty_iff_nonempty.mp (mem_erase.mp hS).1)) (abs_nonneg _)

end GraphClustering.Cycle.Diag
end

