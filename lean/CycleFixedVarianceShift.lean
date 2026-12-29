module

public import CycleFixedVarianceCount
public import CycleFixedVarianceExact
public import CycleFixedShift

/-! The mixed shift and noise terms at each pair of fixed orders. -/

@[expose] public section
open Finset
namespace GraphClustering.Cycle
noncomputable section

variable {n p D M k l : ℕ} [NeZero k] [NeZero l] {d : ℝ}

def fixedShiftConstant (D k l : ℕ) : ℝ :=
  (D : ℝ)^(k+l) * shiftConstant k l *
    ∑ _ : Finset (Slot k), ∑ _ : Slot k → Slot l, (D : ℝ)^(k+l) * (D : ℝ)^(3*(k+l))

theorem fixed_pair_term_le {H : Matrix (Fin n) (Fin n) ℝ}
    (hw : ∀ i j, |H i j| ≤ (D : ℝ)) {m : Fin n × Fin p → ℝ}
    (hd : 0 ≤ d) (hm : ∀ x, |m x| ≤ d)
    (a : (Slot k → Fin n × Fin p) × (Slot l → Fin n × Fin p)) :
    |fixedPairTerm H m a| ≤
      (D : ℝ)^(k+l) * shiftConstant k l *
      ∑ s : Finset (Slot k), ∑ f : Slot k → Slot l, fixedMatchTerm H d s f a := by
  by_cases hw₁ : slotWeight H a.1 = 0
  · simp [fixedPairTerm, fixedMatchTerm, hw₁]
  by_cases hw₂ : slotWeight H a.2 = 0
  · simp [fixedPairTerm, fixedMatchTerm, hw₂]
  simp only [fixedPairTerm, fixedMatchTerm, hw₁, hw₂, ne_eq, not_false_eq_true, true_and]
  rw [abs_mul, abs_mul, pow_add, mul_assoc _ (shiftConstant k l)]
  apply mul_le_mul (mul_le_mul (abs_slotWeight_le hw _) (abs_slotWeight_le hw _)
    (abs_nonneg _) (by positivity)) _ (abs_nonneg _) (by positivity)
  exact shifted_pairing_bound a.1 a.2 m hd hm

theorem fixed_shift_bound [NeZero n] [NeZero p]
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    (hrow : ∀ i, (univ.filter fun j => H i j ≠ 0).card ≤ D)
    (hw : ∀ i j, |H i j| ≤ (D : ℝ))
    (hD : 1 ≤ D) (hnp : n ≤ D*p) (hpn : p ≤ D*n)
    (hd : 1 ≤ d) (hM : k+l ≤ 2*M) {Y : Matrix (Fin n) (Fin p) ℝ}
    (hY : ∀ i j, |Y i j| ≤ d / Real.sqrt n) :
    fixedShiftPair H Y k l ≤ fixedShiftConstant D k l * (d^(4*M) / n) := by
  have hN : 0 < cycleScale (Fin n) (Fin p) := by
    unfold cycleScale
    positivity
  have hd' : 0 ≤ d := by linarith
  let m (e : Fin n × Fin p) := Y e.1 e.2
  have hpair := fixed_pair_term_le (k := k) (l := l) hw
    (show 0 ≤ d / Real.sqrt n by positivity) (m := m) (fun x => hY x.1 x.2)
  rw [fixedShiftPair_slots, div_le_iff₀ (pow_pos hN _)]
  apply (le_trans (sum_le_sum (fun a _ => (le_abs_self _).trans (hpair a))))
  rw [← mul_sum, fixedShiftConstant, mul_assoc _ _ (d^(4*M) / n),
    mul_assoc _ _ (cycleScale (Fin n) (Fin p)^(k+l)), sum_comm]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by positivity) (shiftConstant_nonneg k l))
  simp only [sum_mul]
  refine sum_le_sum fun s _ => ?_
  rw [sum_comm]
  exact sum_le_sum fun f _ => fixed_match_count hH hrow hD hnp hpn hd hM s f

end
end GraphClustering.Cycle
