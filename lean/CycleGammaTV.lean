module

public import CycleGammaTrace
public import CyclePureMoment

/-! Appendix P (60) from purely finite two- and four-trace estimates.
Only scores from the same noise replicate require estimates. -/

@[expose] public section
open Finset MeasureTheory ProbabilityTheory
namespace GraphClustering.Cycle
noncomputable section

variable {ι κ I R : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    [Nonempty ι] [Nonempty κ] [Fintype R] [DecidableEq R]
    (M : ℕ) (A : I → Coordinate ι κ) (s : I → R)

/-- The second inequality of (66), using just finite contractions. -/
theorem pureGamma_abs_error_of_sums (i j : I) {b v : ℝ} (hb : 0 ≤ b)
    (hm : s i = s j →
      |∑ k ∈ Icc 3 M, incompleteTerm κ (A i).c (A j).c (A i).H (A j).H k| ≤ b)
    (hv : s i = s j → Gamma.fourTraceSum M A s i j ≤ v) :
    (∫ z, |pureGamma M A s i j z -
      (if s i = s j then Coordinate.comparison M (A i) (A j) else 0)| ∂noise (R × ι × κ)) ≤
        b + Real.sqrt v := by
  by_cases hs : s i = s j
  · refine scoreGamma_abs_error M (fun i => (A i).c) (fun i => (A i).H)
      (replicateEmbedding s) i j ?_ ?_
    · have h := pureScore_moment_error M A s i j
      refine (congrArg abs h).le.trans ?_
      rw [ite_eq_left hs]
      exact hm hs
    · rw [← Gamma.variance_pureGamma] at hv
      exact hv hs
  · simp only [Gamma.pureGamma_eq_zero M A s i j hs, ite_eq_right hs, sub_zero, abs_zero, integral_zero]
    exact add_nonneg hb (Real.sqrt_nonneg _)

variable [Fintype I] [DecidableEq I]

/-- The smoothed total variation conclusion with no probabilistic
hypotheses. The two assumptions concern explicitly defined finite sums. -/
theorem pureScore_smooth_tv_of_sums {b v η : ℝ} (hb : 0 ≤ b)
    (hm : ∀ i j, s i = s j →
      |∑ k ∈ Icc 3 M, incompleteTerm κ (A i).c (A j).c (A i).H (A j).H k| ≤ b)
    (hv : ∀ i j, s i = s j → Gamma.fourTraceSum M A s i j ≤ v)
    (hη : 0 < η) :
    eventTV (smoothLaw ((noise (R × ι × κ)).map (pureScore M A s)) η)
      (smoothLaw ((noise (comparisonIndex ι R M)).map (comparisonGaussian M A s)) η) ≤
      (b + Real.sqrt v) * (Fintype.card I : ℝ) ^ 2 / η ^ 2 :=
  pureScore_smooth_tv M A s (add_nonneg hb (Real.sqrt_nonneg _))
    (fun i j => pureGamma_abs_error_of_sums M A s i j hb (hm i j) (hv i j)) hη

end
end GraphClustering.Cycle
