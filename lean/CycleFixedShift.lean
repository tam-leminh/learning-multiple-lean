module

public import CycleFixedShiftBounds

/-! Fixed-order second moments. After removing the all-mean and all-noise
terms, charge each surviving multiplicity vector to a compatible injection
between nonempty subsets of slots. The cost depends only on the orders. -/

@[expose] public section
open Finset
namespace GraphClustering.Cycle
noncomputable section

variable {β : Type*} [Fintype β] [DecidableEq β] {k l : ℕ} [NeZero k] [NeZero l]

/-- The uniform bound for the shifted part of two corrected monomials.
The right side counts maps on the entire first trace, so a restriction
with several extensions is allowed to occur more than once. -/
theorem shifted_pairing_bound (w : Slot k → β) (v : Slot l → β)
    (m : β → ℝ) {d : ℝ} (hd : 0 ≤ d) (hm : ∀ x, |m x| ≤ d) :
    |pairingWeight (slotDegree w) (slotDegree v) m m -
      (∏ i, m (w i)) * (∏ j, m (v j)) - pairingWeight (slotDegree w) (slotDegree v) 0 0| ≤
    shiftConstant k l * ∑ s : Finset (Slot k), ∑ f : Slot k → Slot l,
      if partialMatch s f ∧ (∀ i ∈ s, w i = v (f i)) then d^(2*(k+l-s.card)) else 0 := by
  let T (s : Finset (Slot k)) (f : Slot k → Slot l) :=
    if partialMatch s f ∧ (∀ i ∈ s, w i = v (f i)) then d^(2*(k+l-s.card)) else 0
  let B : ℝ := 2^(2*k) * (2*(l:ℝ))^(2*k)
  have hB : 0 ≤ B := by unfold B; positivity
  have hT (s f) : 0 ≤ T s f := by unfold T; split <;> positivity
  have hsum (s) : 0 ≤ ∑ f, T s f := sum_nonneg fun f _ => hT s f
  have hpos : 0 ≤ ∑ s, ∑ f, T s f := sum_nonneg fun s _ => hsum s
  rw [Shift.erase_zero]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _q ∈ univ.erase (0 : Shift.Count w), B * ∑ s, ∑ f, T s f := by
      refine sum_le_sum fun q hq => ?_
      by_cases h : Shift.term w v m q - Shift.term w v 0 q = 0
      · rw [h, abs_zero]
        exact mul_nonneg hB hpos
      obtain ⟨s, f, hsf, hle⟩ := Shift.term_match w v q m hm (ne_of_mem_erase hq) h
      refine hle.trans (mul_le_mul_of_nonneg_left ?_ hB)
      have ht : d^(2*(k+l-s.card)) = T s f := (ite_eq_left hsf).symm
      rw [ht]
      exact (single_le_sum (f := T s) (fun i _ => hT s i) (mem_univ f)).trans
        (single_le_sum (f := fun t => ∑ g, T t g) (fun t _ => hsum t) (mem_univ s))
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hB) hpos
      exact_mod_cast (card_le_univ (univ.erase (0 : Shift.Count w))).trans (Shift.count_card w)

end
end GraphClustering.Cycle
