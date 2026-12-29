module

public import CycleFixedShiftTerms

/-! Uniform control of one multiplicity choice. Only the trace orders
enter the counting factor. -/

@[expose] public section
open Finset
namespace GraphClustering.Cycle.Shift
noncomputable section

variable {β : Type*} [Fintype β] [DecidableEq β] {k l : ℕ}

private theorem pairs_le (w : Slot k → β) (q : Count w) : pairs w q ≤ 2*k := by
  rw [← slotDegree_sum w]
  exact sum_le_sum fun b _ => Nat.le_of_lt_succ (q b).isLt

theorem coefficient_bound [NeZero l] (w : Slot k → β) (v : Slot l → β) (q : Count w) :
    coefficient w v q ≤ 2^(2*k) * (2*l)^(2*k) := by
  have hl : 0 < 2*l := Nat.mul_pos (by decide) (Nat.pos_of_ne_zero (NeZero.ne _))
  unfold coefficient
  rw [prod_mul_distrib]
  refine Nat.mul_le_mul ?_ ?_
  · rw [← slotDegree_sum w, ← prod_pow_eq_pow_sum]
    exact prod_le_prod fun b _ => Nat.choose_le_two_pow _ _
  · refine le_trans ?_ (Nat.pow_le_pow_right hl (pairs_le w q))
    rw [pairs, ← prod_pow_eq_pow_sum]
    refine prod_le_prod fun b _ => (Nat.descFactorial_le_pow _ _).trans ?_
    apply Nat.pow_le_pow_left
    rw [← slotDegree_sum v]
    exact single_le_sum (f := fun x => slotDegree v x) (fun _ _ => Nat.zero_le _) (mem_univ b)

omit [DecidableEq β] in
private theorem right_le (w : Slot k → β) (v : Slot l → β) (q : Count w)
    (hc : coefficient w v q ≠ 0) (b : β) : (q b).val ≤ slotDegree v b := by
  by_contra! h
  apply hc
  exact prod_eq_zero (mem_univ b) (by rw [Nat.descFactorial_eq_zero_iff_lt.mpr h, mul_zero])

private theorem exponent_sum (w : Slot k → β) (v : Slot l → β) (q : Count w)
    (hc : coefficient w v q ≠ 0) :
    ∑ b, exponent w v q b = 2 * (k+l-pairs w q) := by
  have hw (b : β) := Nat.le_of_lt_succ (q b).isLt
  have hv := right_le w v q hc
  have hl : pairs w q ≤ 2*l := by
    rw [← slotDegree_sum v]
    exact sum_le_sum fun b _ => hv b
  have hk := pairs_le w q
  unfold exponent
  rw [sum_add_distrib, sum_tsub_distrib _ (fun b _ => hw b),
    sum_tsub_distrib _ (fun b _ => hv b), slotDegree_sum, slotDegree_sum]
  unfold pairs at *
  omega

omit [DecidableEq β] in
private theorem term_cancel (w : Slot k → β) (v : Slot l → β) (q : Count w)
    (m : β → ℝ) (h : (∑ b, exponent w v q b) = 0) :
    term w v m q - term w v 0 q = 0 := by
  have hz (b : β) : exponent w v q b = 0 :=
    Nat.eq_zero_of_le_zero (h ▸ single_le_sum (f := exponent w v q)
      (fun _ _ => Nat.zero_le _) (mem_univ b))
  simp [term, hz]

omit [DecidableEq β] in
private theorem term_zero (w : Slot k → β) (v : Slot l → β) (q : Count w)
    (h : (∑ b, exponent w v q b) ≠ 0) :
    term w v 0 q = 0 := by
  unfold term
  simp only [Pi.zero_apply, prod_pow_eq_pow_sum, zero_pow h, mul_zero]

/-- A surviving multiplicity vector has a compatible partial matching.
Each unpaired occurrence costs at most d. -/
theorem term_match [NeZero l] (w : Slot k → β) (v : Slot l → β) (q : Count w)
    (m : β → ℝ) {d : ℝ} (hm : ∀ b, |m b| ≤ d)
    (hq : q ≠ 0) (ht : term w v m q - term w v 0 q ≠ 0) :
    ∃ (s : Finset (Slot k)) (f : Slot k → Slot l),
      (partialMatch s f ∧ ∀ i ∈ s, w i = v (f i)) ∧
      |term w v m q - term w v 0 q| ≤
        (2^(2*k) * (2*(l:ℝ))^(2*k)) * d^(2*(k+l-s.card)) := by
  have hc : coefficient w v q ≠ 0 := by
    intro h
    simp [term, h] at ht
  have hr : 0 < pairs w q := by
    by_contra! h
    apply hq
    funext b
    ext
    exact Nat.eq_zero_of_le_zero
      ((single_le_sum (f := fun x => (q x).val) (fun _ _ => Nat.zero_le _) (mem_univ b)).trans h)
  have he : (∑ b, exponent w v q b) ≠ 0 := fun h => ht (term_cancel w v q m h)
  have hlt : pairs w q < 2*k ∨ pairs w q < 2*l := by
    rw [exponent_sum w v q hc] at he
    omega
  obtain ⟨s, f, hcard, hsf⟩ := compatible_partial_match w v (fun b => (q b).val)
    (fun b => Nat.le_of_lt_succ (q b).isLt) (right_le w v q hc) hr hlt
  refine ⟨s, f, hsf, ?_⟩
  change s.card = pairs w q at hcard
  rw [hcard, ← exponent_sum w v q hc, term_zero w v q he, sub_zero, term,
    abs_mul, Nat.abs_cast, abs_prod, ← prod_pow_eq_pow_sum]
  refine mul_le_mul ?_ ?_ (prod_nonneg (fun _ _ => abs_nonneg _)) (by positivity)
  · exact_mod_cast coefficient_bound w v q
  · refine prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun b _ => ?_)
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hm b) _

end
end GraphClustering.Cycle.Shift
