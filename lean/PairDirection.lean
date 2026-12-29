module

public import CycleMean
public import Mathlib.Probability.Moments.Variance

/-! Appendix E, Case 2. Concentration of the squared length of the Gaussian direction. -/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Polynomial GraphClustering.Cycle

namespace GraphClustering.PairTest

private theorem he_two (x : ℝ) : He 2 x = x ^ 2 - 1 := by
  change aeval x (hermite (1 + 1)) = _
  rw [hermite_succ, hermite_one, derivative_X, map_sub, map_mul, aeval_X, map_one, sq]

private theorem he_two_memLp : MemLp (He 2) 2 (gaussianReal 0 1) := by
  have h : Integrable (He 2) (gaussianReal 0 1) := by
    simpa only [add_zero] using integrable_He_shift 2 0
  apply (memLp_two_iff_integrable_sq h.1).mpr
  simpa only [sq, add_zero] using integrable_He_mul_He_shift 2 2 0 0

private theorem he_two_zero : (∫ x, He 2 x ∂gaussianReal 0 1) = 0 := by
  simpa using integral_He_shift 2 0

private theorem he_two_variance : variance (He 2) (gaussianReal 0 1) = 2 := by
  rw [variance_eq_sub he_two_memLp, he_two_zero]
  simp only [Pi.pow_apply, sq, integral_He_mul_He, ite_true, Nat.factorial_two,
    Nat.cast_ofNat, zero_mul, sub_zero]

/-- The degree-two Hermite polynomial centers each squared coordinate.
Its variance is 2, so the sum over independent coordinates has variance 2p. -/
theorem direction_concentration {p : ℕ} {t : ℝ} (hp : 0 < p) (ht : 0 < t) :
    (noise (Fin p)).real {w | t < |(∑ j : Fin p, (w j)^2) / (p : ℝ) - 1|} ≤
      2 / ((p : ℝ) * t^2) := by
  let μ := fun _ : Fin p => gaussianReal 0 1
  let S := fun w : Fin p → ℝ => ∑ i, He 2 (w i)
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  have hi (i : Fin p) : MemLp (fun w => He 2 (w i)) 2 (Measure.pi μ) :=
    he_two_memLp.comp_measurePreserving (measurePreserving_eval μ i)
  have hs : MemLp S 2 (Measure.pi μ) := memLp_finsetSum _ fun i _ => hi i
  have hmean : (∫ w, S w ∂Measure.pi μ) = 0 := by
    unfold S
    rw [integral_finsetSum _ (fun i _ => (hi i).integrable (by norm_num))]
    exact Finset.sum_eq_zero fun i _ =>
      (integral_comp_eval (μ := μ) (i := i) he_two_memLp.aestronglyMeasurable).trans
        he_two_zero
  have hv : variance S (Measure.pi μ) = (p : ℝ) * 2 := by
    have h := variance_sum_pi (μ := μ) (X := fun _ => He 2) (fun _ => he_two_memLp)
    simp only [he_two_variance, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, μ] at h
    convert h using 2
    ext w
    simp only [S, Finset.sum_apply]
  have hcheb := meas_ge_le_variance_div_sq hs (mul_pos ht hp')
  rw [hmean, hv] at hcheb
  refine (measureReal_mono (μ := Measure.pi μ) (s₂ :=
    {w | t * p ≤ |S w - 0|}) ?_).trans ?_
  · intro w hw
    change t < |(∑ j : Fin p, (w j)^2) / (p : ℝ) - 1| at hw
    change t * p ≤ |S w - 0|
    have heq : S w = (∑ i, (w i)^2) - (p : ℝ) := by
      simp [S, he_two, Finset.sum_sub_distrib]
    rw [sub_zero, heq]
    rw [← div_self hp'.ne', ← sub_div, abs_div, abs_of_pos hp', lt_div_iff₀ hp'] at hw
    exact hw.le
  · refine (ENNReal.toReal_le_of_le_ofReal (by positivity) hcheb).trans ?_
    exact le_of_eq (by field_simp)

end GraphClustering.PairTest
end
