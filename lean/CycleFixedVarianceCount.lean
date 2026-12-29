module

public import CycleFixedVarianceScale
public import CycleFixedCount

/-! Bound the supported assignments of a given partial matching together
with the remaining powers of the entrywise shift bound. -/

@[expose] public section
open Finset
namespace GraphClustering.Cycle
noncomputable section

variable {n p D M k l : ℕ} {d : ℝ}

theorem fixed_card_le {s : Finset (Slot k)} {f : Slot k → Slot l}
    (hs : partialMatch s f) : s.card ≤ k+l := by
  have hk := card_le_univ s
  have hl := card_le_univ (s.image f)
  rw [card_image_of_injOn hs.2.1] at hl
  simp only [Slot, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at hk hl
  omega

variable [NeZero k] [NeZero l]

def fixedMatchTerm (H : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (s : Finset (Slot k))
    (f : Slot k → Slot l) (a : (Slot k → Fin n × Fin p) × (Slot l → Fin n × Fin p)) : ℝ :=
  if partialMatch s f ∧ slotWeight H a.1 ≠ 0 ∧ slotWeight H a.2 ≠ 0 ∧
      (∀ i ∈ s, a.1 i = a.2 (f i)) then t^(2*(k+l-s.card)) else 0

theorem fixed_match_count [NeZero n] [NeZero p]
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    (hrow : ∀ i, (univ.filter fun j => H i j ≠ 0).card ≤ D)
    (hD : 1 ≤ D) (hnp : n ≤ D*p) (hpn : p ≤ D*n)
    (hd : 1 ≤ d) (hM : k+l ≤ 2*M) (s : Finset (Slot k)) (f : Slot k → Slot l) :
    (∑ a : (Slot k → Fin n × Fin p) × (Slot l → Fin n × Fin p),
      fixedMatchTerm H (d / Real.sqrt n) s f a) ≤
      (D : ℝ)^(k+l) * (D : ℝ)^(3*(k+l)) * (d^(4*M) / n) *
        cycleScale (Fin n) (Fin p)^(k+l) := by
  have hN : 0 ≤ cycleScale (Fin n) (Fin p) := Real.sqrt_nonneg _
  have hd' : 0 ≤ d := by linarith
  by_cases hs : partialMatch s f
  · have hcount := partial_pair_count hH hrow hD (Nat.le_mul_of_pos_left n hD) hpn s f hs
    simp only [fixedMatchTerm, hs, true_and, ← sum_filter, sum_const, nsmul_eq_mul]
    have hc := fixed_card_le hs
    have hk : 0 < k := NeZero.pos k
    have hscale := fixed_scale_bound hD (NeZero.pos n) hnp hd
      (by omega : 1 ≤ k+l) (by omega : k+l-s.card ≤ k+l) hM
    calc
      _ ≤ ((D^(k+l) * (D*n)^(2*(k+l)-s.card-1) : ℕ) : ℝ) *
          (d / Real.sqrt n)^(2*(k+l-s.card)) := by
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcount) (by positivity)
      _ ≤ _ := by
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
          show 2*(k+l)-s.card-1 = (k+l)+(k+l-s.card)-1 by omega, mul_assoc]
        apply (mul_le_mul_of_nonneg_left hscale (pow_nonneg (Nat.cast_nonneg D) (k+l))).trans
        exact le_of_eq (by ring)
  · simp only [fixedMatchTerm, hs, false_and, ite_false, sum_const_zero]
    positivity

end
end GraphClustering.Cycle
