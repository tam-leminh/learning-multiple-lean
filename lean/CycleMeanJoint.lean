module

public import CycleMeanReplicates

/-! Appendix P. The second moment of an arbitrary linear combination
under its actual product Gaussian law, retaining cross terms with signs. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Matrix Finset
namespace GraphClustering.Cycle
noncomputable section

/-- Fixed data for one coordinate of the score vector in (55). -/
structure Coordinate (ι κ : Type*) where
  H : Matrix ι ι ℝ
  symm : H.IsSymm
  ν : ℝ
  strength : 0 ≤ ν
  X : ι → ℝ
  U : κ → ℝ
  c : ℕ → ℝ

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]

namespace Coordinate

def offset (A : Coordinate ι κ) := shift (cycleScale ι κ) A.ν A.X A.U

def level (A : Coordinate ι κ) := signal A.H A.ν A.X A.U

def value (A : Coordinate ι κ) (M : ℕ) (z : ι × κ → ℝ) :=
  weightedScore M A.c A.H (noiseMatrix z + A.offset)

def centered (A : Coordinate ι κ) (M : ℕ) (z : ι × κ → ℝ) :=
  A.value M z - weightedMean M A.c A.level

def comparison (M : ℕ) (A B : Coordinate ι κ) :=
  comparisonCov M A.c B.c A.H B.H

variable [DecidableEq κ]

/-- The finite remainder for a shared replicate. Different coordinates
can have different matrices, strengths, latent vectors and coefficients. -/
def remainder (M : ℕ) (A B : Coordinate ι κ) : ℝ :=
  (∑ k ∈ Icc 3 M, incompleteTerm κ A.c B.c A.H B.H k) +
    ∑ k ∈ Icc 3 M, ∑ l ∈ Icc 3 M, (A.c k / (2*k)) * (B.c l / (2*l)) *
      (rawPair A.H B.H A.offset B.offset k l -
        rawPair A.H B.H (0 : Matrix ι κ ℝ) 0 k l - A.level^k * B.level^l)

variable [Nonempty ι] [Nonempty κ]

theorem covariance_value (M : ℕ) (A B : Coordinate ι κ) :
    covariance (A.value M) (B.value M) (noise (ι × κ)) =
      comparison M A B + remainder M A B := by
  let _ : IsProbabilityMeasure (noise (ι × κ)) := by unfold noise; infer_instance
  unfold value
  rw [covariance_eq_sub (memLp_weightedScore M A.c A.H A.offset)
      (memLp_weightedScore M B.c B.H B.offset)]
  unfold offset
  rw [integral_weightedScore M A.c A.H A.strength A.X A.U,
    integral_weightedScore M B.c B.H B.strength B.X B.U,
    remainder, comparison, ← add_assoc, ← rawPair_noise_sum κ M A.c B.c A.H B.symm]
  simp only [Pi.mul_apply, integral_weightedScore_mul]
  unfold weightedMean
  rw [sum_mul]
  simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  unfold offset level
  ring

end Coordinate

variable {I R : Type*} [Fintype I] [Fintype R] [DecidableEq R] [DecidableEq κ]
  [Nonempty ι] [Nonempty κ]

/-- Exact moment. The first term is bᵀΣb from (56). Terms with different
noise replicates vanish, including when the score weights coincide. -/
theorem joint_score_second_moment (M : ℕ) (A : I → Coordinate ι κ) (s : I → R) (b : I → ℝ) :
    (∫ z, |∑ i, b i * (A i).centered M (z (s i))|^2
        ∂Measure.pi (fun _ : R => noise (ι × κ))) =
      replicateForm s b (fun i j => Coordinate.comparison M (A i) (A j)) +
      replicateForm s b (fun i j => Coordinate.remainder M (A i) (A j)) := by
  let _ : IsProbabilityMeasure (noise (ι × κ)) := by unfold noise; infer_instance
  have h (i : I) : MemLp ((A i).value M) 2 (noise (ι × κ)) :=
    memLp_weightedScore M (A i).c (A i).H (A i).offset
  have hc (i : I) (x : ι × κ → ℝ) :
      (A i).centered M x = (A i).value M x - ∫ z, (A i).value M z ∂noise (ι × κ) := by
    exact congrArg ((A i).value M x - ·)
      (integral_weightedScore M (A i).c (A i).H (A i).strength (A i).X (A i).U).symm
  simp only [hc]
  rw [replicate_centered_sq h s b]
  simp only [replicateForm, Coordinate.covariance_value, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split <;> simp [mul_add]

/-- The order-two case of (64) for a linear combination, conditional only
on regrouping the finite remainder and proving the local diagram bounds,
the small-error assumptions and the comparison variance bound. -/
theorem joint_score_second_moment_of_diagrams {ρ : Type*} {M : ℕ}
    (A : I → Coordinate ι κ) (s : I → R) (b : I → ℝ) {v₀ K J L : ℝ}
    (hv : max 1 (replicateForm s b (fun i j => Coordinate.comparison M (A i) (A j))) ≤ v₀)
    (D : ResidualTerms ρ)
    (hsum : replicateForm s b (fun i j => Coordinate.remainder M (A i) (A j)) =
      signedResidualSum D M)
    (hd : ResidualBounds D (Fintype.card ι) M 2 2 K J L) (hL : 1 ≤ L)
    (ha : cycleError M (Fintype.card ι) L ≤ 1) (hK : 0 ≤ K) (hJ : 0 ≤ J)
    (hs : 27 * (countConstant (4*K*J) * (2:ℝ)^5 * cycleError M (Fintype.card ι) L) ≤ 1/2) :
    (∫ z, |∑ i, b i * (A i).centered M (z (s i))|^2
        ∂Measure.pi (fun _ : R => noise (ι × κ))) ≤
      (1 + 54 * countConstant (4*K*J) * 2^5 * cycleError M (Fintype.card ι) L) * v₀ := by
  have hr := signedResidualSum_bound hd Fintype.card_pos hL ha hK hJ hs
  rw [joint_score_second_moment, hsum, add_mul, one_mul]
  exact add_le_add (max_le_iff.mp hv).2 (((le_abs_self _).trans hr).trans
    (le_mul_of_one_le_right ((abs_nonneg _).trans hr) (max_le_iff.mp hv).1))

end
end GraphClustering.Cycle
