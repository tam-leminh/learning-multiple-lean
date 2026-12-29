module

public import CycleMeanVariance

/-! The score variance for an arbitrary deterministic shift. Isolate the part of
each cross moment containing both a noise pairing and an unmatched slot. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Matrix Finset
namespace GraphClustering.Cycle
noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def fixedMean (H : Matrix ι ι ℝ) (Y : Matrix ι κ ℝ) (k : ℕ) : ℝ :=
  trace ((H * Y * Yᵀ) ^ k) / cycleScale ι κ ^ k

def fixedShiftPair (H : Matrix ι ι ℝ) (Y : Matrix ι κ ℝ) (k l : ℕ) : ℝ :=
  rawPair H H Y Y k l - fixedMean H Y k * fixedMean H Y l -
    rawPair H H (0 : Matrix ι κ ℝ) 0 k l

theorem fixed_variance_decomp [Nonempty ι] [Nonempty κ] (M : ℕ) (a : ℕ → ℝ)
    {H : Matrix ι ι ℝ} (hH : H.IsSymm) (Y : Matrix ι κ ℝ) :
    variance (fun z => weightedScore M a H (noiseMatrix z + Y)) (noise (ι × κ)) =
      comparisonCov M a a H H + (∑ k ∈ Icc 3 M, incompleteTerm κ a a H H k) +
      ∑ k ∈ Icc 3 M, ∑ l ∈ Icc 3 M, (a k / (2*k)) * (a l / (2*l)) *
        fixedShiftPair H Y k l := by
  let _ : IsProbabilityMeasure (noise (ι × κ)) := by unfold noise; infer_instance
  have hmean : (∫ z, weightedScore M a H (noiseMatrix z + Y) ∂noise (ι × κ)) =
      ∑ k ∈ Icc 3 M, a k / (2*k) * fixedMean H Y k := by
    unfold weightedScore
    rw [integral_finsetSum _ (fun k _ => (integrable_cycle k H Y).const_mul (a k / (2*k)))]
    refine sum_congr rfl fun k _ => ?_
    rw [integral_const_mul, integral_cycle, fixedMean]
  rw [variance_eq_sub (memLp_weightedScore M a H Y), hmean, ← rawPair_noise_sum κ M a a H hH]
  simp only [Pi.pow_apply, sq, integral_weightedScore_mul]
  rw [sum_mul]
  simp only [mul_sum]
  simp only [← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  unfold fixedShiftPair
  ring

omit [Fintype ι] [Fintype κ] [DecidableEq ι] in
theorem abs_slotWeight_le {k : ℕ} [NeZero k] {H : Matrix ι ι ℝ} {D : ℕ}
    (hw : ∀ i j, |H i j| ≤ (D : ℝ)) (w : Slot k → ι × κ) :
    |slotWeight H w| ≤ (D : ℝ)^k := by
  rw [slotWeight, abs_prod]
  calc
    _ ≤ ∏ _ : Fin k, (D : ℝ) := by
      refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
      split
      · rw [mul_one]
        exact hw _ _
      · simp
    _ = _ := by simp

theorem fixedMean_slots (H : Matrix ι ι ℝ) (Y : Matrix ι κ ℝ) (k : ℕ) [NeZero k] :
    fixedMean H Y k =
      (∑ w : Slot k → ι × κ, slotWeight H w * ∏ i, Y (w i).1 (w i).2) /
        cycleScale ι κ ^ k := by
  rw [fixedMean, ← eval_tracePolynomial, tracePolynomial_slots]
  simp only [map_sum, map_mul, map_prod, MvPolynomial.eval_C, MvPolynomial.eval_X]

def fixedPairTerm {k l : ℕ} [NeZero k] [NeZero l] (H : Matrix ι ι ℝ)
    (m : ι × κ → ℝ) (a : (Slot k → ι × κ) × (Slot l → ι × κ)) : ℝ :=
  slotWeight H a.1 * slotWeight H a.2 *
    (pairingWeight (slotDegree a.1) (slotDegree a.2) m m -
     (∏ i, m (a.1 i)) * (∏ j, m (a.2 j)) - pairingWeight (slotDegree a.1) (slotDegree a.2) 0 0)

theorem fixedShiftPair_slots (H : Matrix ι ι ℝ) (Y : Matrix ι κ ℝ)
    (k l : ℕ) [NeZero k] [NeZero l] :
    fixedShiftPair H Y k l =
      (∑ a : (Slot k → ι × κ) × (Slot l → ι × κ),
        fixedPairTerm H (fun e => Y e.1 e.2) a) / cycleScale ι κ ^ (k+l) := by
  rw [fixedShiftPair, fixedMean_slots, fixedMean_slots, div_mul_div_comm,
    ← pow_add, rawPair, rawPair, ← sub_div, ← sub_div, Fintype.sum_prod_type]
  simp only [pairingSum_monomial_pairs _ _ _ _ (tracePolynomial_monomials κ H k)
    _ _ (tracePolynomial_monomials κ H l)]
  rw [sum_mul]
  simp only [mul_sum, ← sum_sub_distrib]
  refine congrArg (· / cycleScale ι κ ^ (k+l)) (sum_congr rfl fun w _ =>
    sum_congr rfl fun v _ => ?_)
  unfold fixedPairTerm
  simp only [Matrix.zero_apply]
  rw [show (fun _ : ι × κ => (0 : ℝ)) = 0 by rfl]
  ring

end
end GraphClustering.Cycle
