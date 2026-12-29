module

public import CycleCount
public import CycleMeanVariance

/-! Appendix P, second moment of one score coordinate. The remaining
combinatorial task is to group the explicit finite remainder into diagrams
satisfying the local counting and contraction estimates of Step 3. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Matrix Finset
namespace GraphClustering.Cycle
noncomputable section

variable {ρ : Type*} {n M : ℕ} {K J L : ℝ}

/-- Signed sum before the triangle inequality. Two traces contain at most
4M positions altogether, so no more than 4M string pairs can occur. -/
def signedResidualSum (D : ResidualTerms ρ) (M : ℕ) : ℝ :=
  ∑ P ∈ range (4*M+1), ∑ t ∈ range (2*P+1) ×ˢ range (2*P+1) ×ˢ range (2*P+1),
    ∑ d ∈ D.entries P t, D.value d

theorem signedResidualSum_bound {D : ResidualTerms ρ}
    (hd : ResidualBounds D n M 2 2 K J L) (hn : 1 ≤ n) (hL : 1 ≤ L)
    (ha : cycleError M n L ≤ 1) (hK : 0 ≤ K) (hJ : 0 ≤ J)
    (hs : 27 * (countConstant (4*K*J) * (2:ℝ)^5 * cycleError M n L) ≤ 1/2) :
    |signedResidualSum D M| ≤ 54 * countConstant (4*K*J) * 2^5 * cycleError M n L := by
  obtain ⟨hsum, hbound⟩ := residual_sum_bound hd hn hL ha hK hJ (by decide) (by decide)
    (by simpa using hs)
  have hnonneg (P : ℕ) : 0 ≤ residualLevel D P :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
  calc
    _ ≤ ∑ P ∈ range (4*M+1), residualLevel D P := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun P _ => ?_)
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t _ => ?_)
      exact abs_sum_le_sum_abs _ _
    _ ≤ ∑' P, residualLevel D P := hsum.sum_le_tsum _ (fun P _ => hnonneg P)
    _ ≤ _ := by
      norm_num at hbound
      linarith only [hbound]

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [Nonempty ι] [Nonempty κ]

/-- Equation (64) for a single coordinate and h = 2, given a decomposition
of the remaining terms into diagrams with the local estimates of (62)–(63).
The identity equating the finite sums and the local bounds are hypotheses. -/
theorem score_second_moment_of_diagrams (a : ℕ → ℝ) {H : Matrix ι ι ℝ} (hH : H.IsSymm)
    {ν : ℝ} (hν : 0 ≤ ν) (X : ι → ℝ) (U : κ → ℝ) {v₀ : ℝ}
    (hv : max 1 (comparisonCov M a a H H) ≤ v₀)
    (D : ResidualTerms ρ)
    (hsum : scoreRemainder M a H (shift (cycleScale ι κ) ν X U) (signal H ν X U) =
      signedResidualSum D M)
    (hd : ResidualBounds D (Fintype.card ι) M 2 2 K J L) (hL : 1 ≤ L)
    (ha : cycleError M (Fintype.card ι) L ≤ 1) (hK : 0 ≤ K) (hJ : 0 ≤ J)
    (hs : 27 * (countConstant (4*K*J) * (2:ℝ)^5 * cycleError M (Fintype.card ι) L) ≤ 1/2) :
    (∫ z, |weightedScore M a H (noiseMatrix z + shift (cycleScale ι κ) ν X U) -
        weightedMean M a (signal H ν X U)|^2 ∂noise (ι × κ)) ≤
      (1 + 54 * countConstant (4*K*J) * 2^5 * cycleError M (Fintype.card ι) L) * v₀ := by
  have hr := signedResidualSum_bound hd Fintype.card_pos hL ha hK hJ hs
  let Y := shift (cycleScale ι κ) ν X U
  simp only [sq_abs]
  rw [← integral_weightedScore M a H hν X U,
    ← variance_eq_integral (memLp_weightedScore M a H Y).aemeasurable,
    variance_weightedScore M a hH hν X U, hsum, add_mul, one_mul]
  exact add_le_add (max_le_iff.mp hv).2 (((le_abs_self _).trans hr).trans
    (le_mul_of_one_le_right ((abs_nonneg _).trans hr) (max_le_iff.mp hv).1))

end
end GraphClustering.Cycle
