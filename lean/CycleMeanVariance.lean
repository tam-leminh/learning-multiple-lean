module

public import CycleMeanScore

/-! Appendix P, equation (64) at order two. Decompose the variance
exactly into (56), incomplete permutations and terms involving the shift. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Matrix Finset
namespace GraphClustering.Cycle
noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- The comparison covariance for a shared noise replicate. -/
def comparisonCov (M : ℕ) (a b : ℕ → ℝ) (H G : Matrix ι ι ℝ) : ℝ :=
  ∑ k ∈ Icc 3 M, a k * b k / (2*k) * (trace (H * G) / Fintype.card ι)^k

/-- Bijections that do not preserve every row and column edge. -/
def incompleteTerm (κ : Type*) [Fintype κ] [DecidableEq κ] (a b : ℕ → ℝ)
    (H G : Matrix ι ι ℝ) (k : ℕ) : ℝ :=
  if hk : k ≠ 0 then
    letI : NeZero k := ⟨hk⟩
    ∑ σ : IncompletePair k, (a k / (2*k)) * (b k / (2*k)) * pairContribution κ H G σ.1
  else 0

private theorem rawPair_noise (κ : Type*) [Fintype κ] (H G : Matrix ι ι ℝ) (k l : ℕ) :
    rawPair H G (0 : Matrix ι κ ℝ) 0 k l =
      ∫ z, cycle k H (noiseMatrix z) * cycle l G (noiseMatrix z) ∂noise (ι × κ) := by
  simpa only [rawPair, add_zero] using
    (integral_cycle_mul k l H G (0 : Matrix ι κ ℝ) 0).symm

theorem rawPair_noise_sum (κ : Type*) [Fintype κ] [DecidableEq κ] [Nonempty ι] [Nonempty κ]
    (M : ℕ) (a b : ℕ → ℝ) (H : Matrix ι ι ℝ) {G : Matrix ι ι ℝ} (hG : G.IsSymm) :
    (∑ k ∈ Icc 3 M, ∑ l ∈ Icc 3 M,
        (a k / (2*k)) * (b l / (2*l)) * rawPair H G (0 : Matrix ι κ ℝ) 0 k l) =
      comparisonCov M a b H G + ∑ k ∈ Icc 3 M, incompleteTerm κ a b H G k := by
  rw [comparisonCov, ← sum_add_distrib]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k ≠ 0 := (lt_of_lt_of_le (by decide : 0 < 3) (mem_Icc.mp hk).1).ne'
  let _ : NeZero k := ⟨hk'⟩
  rw [sum_eq_single_of_mem k hk]
  · rw [rawPair_noise, weighted_cycle_noise_decomposition κ H hG k, incompleteTerm,
      dite_eq_left hk']
  · intro l _ hl
    rw [rawPair_noise, integral_cycle_mul_noise_of_ne κ (Ne.symm hl), mul_zero]

/-- The finite sum of incomplete noise matchings and shifted pairings
after removing both the all-noise and the all-mean contributions. -/
def scoreRemainder (M : ℕ) (a : ℕ → ℝ) (H : Matrix ι ι ℝ) (Y : Matrix ι κ ℝ) (s : ℝ) : ℝ :=
  (∑ k ∈ Icc 3 M, incompleteTerm κ a a H H k) +
    ∑ k ∈ Icc 3 M, ∑ l ∈ Icc 3 M, (a k / (2*k)) * (a l / (2*l)) *
      (rawPair H H Y Y k l - rawPair H H (0 : Matrix ι κ ℝ) 0 k l - s^k * s^l)

/-- Exact variance under the rank-one alternative, including zero signal.
The only error term is an explicit finite sum with no remaining integrals. -/
theorem variance_weightedScore [Nonempty ι] [Nonempty κ] (M : ℕ) (a : ℕ → ℝ)
    {H : Matrix ι ι ℝ} (hH : H.IsSymm) {ν : ℝ} (hν : 0 ≤ ν) (X : ι → ℝ) (U : κ → ℝ) :
    variance (fun z => weightedScore M a H (noiseMatrix z + shift (cycleScale ι κ) ν X U))
        (noise (ι × κ)) =
      comparisonCov M a a H H + scoreRemainder M a H (shift (cycleScale ι κ) ν X U)
        (signal H ν X U) := by
  let _ : IsProbabilityMeasure (noise (ι × κ)) := by unfold noise; infer_instance
  let Y := shift (cycleScale ι κ) ν X U
  rw [variance_eq_sub (memLp_weightedScore M a H Y), integral_weightedScore M a H hν X U,
    scoreRemainder, ← add_assoc, ← rawPair_noise_sum κ M a a H hH]
  simp only [Pi.pow_apply, sq, integral_weightedScore_mul]
  unfold weightedMean
  rw [sum_mul]
  simp only [mul_sum]
  simp only [← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  ring

end
end GraphClustering.Cycle
