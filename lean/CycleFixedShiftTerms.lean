module

public import CycleFixedShiftMatch
public import CycleMeanPair
public import Mathlib.Data.Nat.Choose.Bounds

/-! Expand the shifted Hermite product by multiplicities. Remove the
all-mean term. Subtracting the zero shift removes the all-noise terms. -/

@[expose] public section
open Finset
namespace GraphClustering.Cycle.Shift
noncomputable section

variable {β : Type*} [Fintype β] {k l : ℕ}

/-- A choice of how many positions in the first trace are paired at each entry. -/
abbrev Count (w : Slot k → β) := (b : β) → Fin (slotDegree w b + 1)

def pairs (w : Slot k → β) (q : Count w) : ℕ := ∑ b, (q b).val

def coefficient (w : Slot k → β) (v : Slot l → β) (q : Count w) : ℕ :=
  ∏ b, (slotDegree w b).choose (q b) * (slotDegree v b).descFactorial (q b)

def exponent (w : Slot k → β) (v : Slot l → β) (q : Count w) (b : β) : ℕ :=
  (slotDegree w b - (q b).val) + (slotDegree v b - (q b).val)

def term (w : Slot k → β) (v : Slot l → β) (m : β → ℝ) (q : Count w) : ℝ :=
  coefficient w v q * ∏ b, m b ^ exponent w v q b

variable [DecidableEq β]

theorem expand (w : Slot k → β) (v : Slot l → β) (m : β → ℝ) :
    pairingWeight (slotDegree w) (slotDegree v) m m = ∑ q : Count w, term w v m q := by
  unfold pairingWeight
  simp only [← Fin.sum_univ_eq_sum_range]
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun q _ => ?_
  simp only [term, coefficient, exponent, Nat.cast_prod, Nat.cast_mul, pow_add, mul_assoc,
    prod_mul_distrib]

private theorem term_zero_count (w : Slot k → β) (v : Slot l → β) (m : β → ℝ) :
    term w v m 0 = (∏ i, m (w i)) * (∏ j, m (v j)) := by
  simp [term, coefficient, exponent, pow_add, prod_mul_distrib, slotDegree_product]

theorem erase_zero [NeZero k] (w : Slot k → β) (v : Slot l → β) (m : β → ℝ) :
    pairingWeight (slotDegree w) (slotDegree v) m m -
        (∏ i, m (w i)) * (∏ j, m (v j)) -
        pairingWeight (slotDegree w) (slotDegree v) 0 0 =
      ∑ q ∈ univ.erase (0 : Count w), (term w v m q - term w v 0 q) := by
  rw [expand, expand, sum_erase_eq_sub (mem_univ _), sum_sub_distrib, term_zero_count,
    term_zero_count]
  have hzero : (∏ i, (0 : β → ℝ) (w i)) = 0 :=
    prod_eq_zero (mem_univ ((0 : Fin k), false)) rfl
  rw [hzero, zero_mul, sub_zero]
  ring

theorem count_card (w : Slot k → β) :
    Fintype.card (Count w) ≤ 2^(2*k) := by
  rw [show Fintype.card (Count w) = ∏ b, (slotDegree w b + 1) by
    simp [Count, Fintype.card_pi]]
  rw [← slotDegree_sum w, ← prod_pow_eq_pow_sum]
  exact prod_le_prod fun b _ => Nat.succ_le_of_lt Nat.lt_two_pow_self

end
end GraphClustering.Cycle.Shift
