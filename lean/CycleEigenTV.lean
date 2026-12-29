module

public import CycleEigenMoment
public import CycleInterpolation
public import CycleGaussian

/-! Lemma 22(iii), Step 5. Specialization to the actual scores and the
Gaussian comparison vector with shared or independent replicates. -/

@[expose] public section
open MeasureTheory ProbabilityTheory
namespace GraphClustering.Cycle
noncomputable section

variable {ι κ I R : Type*}

/-- Position of an entry within its replicate of the noise matrix. -/
def replicateEmbedding (s : I → R) (i : I) : ι × κ ↪ R × ι × κ :=
  ⟨fun p => (s i, p), fun _ _ h => congrArg Prod.snd h⟩

variable [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    [Fintype R] [DecidableEq R] [Fintype I] [DecidableEq I]
    (M : ℕ) (A : I → Coordinate ι κ) (s : I → R)

def pureScore : (R × ι × κ → ℝ) → I → ℝ :=
  unshiftedScore M (fun i => (A i).c) (fun i => (A i).H) (replicateEmbedding s)

def pureGamma : I → I → (R × ι × κ → ℝ) → ℝ :=
  scoreGamma M (fun i => (A i).c) (fun i => (A i).H) (replicateEmbedding s)

/-- The comparison (60), given the mean absolute discrepancy in (66). -/
theorem pureScore_smooth_tv {b η : ℝ} (hb : 0 ≤ b)
    (he : ∀ i j, (∫ z, |pureGamma M A s i j z -
      (if s i = s j then Coordinate.comparison M (A i) (A j) else 0)| ∂noise (R × ι × κ)) ≤ b)
    (hη : 0 < η) :
    eventTV (smoothLaw ((noise (R × ι × κ)).map (pureScore M A s)) η)
      (smoothLaw ((noise (comparisonIndex ι R M)).map (comparisonGaussian M A s)) η) ≤
      b * (Fintype.card I : ℝ) ^ 2 / η ^ 2 := by
  let _ : IsProbabilityMeasure (noise (R × ι × κ)) := by unfold noise; infer_instance
  let _ : IsProbabilityMeasure (noise (comparisonIndex ι R M)) := by unfold noise; infer_instance
  let a := fun i => (A i).c
  let H := fun i => (A i).H
  let e := replicateEmbedding (ι := ι) (κ := κ) s
  exact stein_smooth_tv (S := fun i j =>
    if s i = s j then Coordinate.comparison M (A i) (A j) else 0)
    (measurable_unshiftedScore M a H e) (measurable_comparisonGaussian M A s)
    (integrable_unshiftedScore M a H e) (integrable_comparisonGaussian M A s)
    (integrable_scoreGamma M a H e) (steinIdentity_unshiftedScore M a H e)
    (stein_comparisonGaussian M A s) hb he hη

/-- It suffices to bound the two-trace moment error and the variance of
the derivative pairing. No invertibility of the comparison covariance is needed. -/
theorem pureScore_smooth_tv_of_moments {b v η : ℝ} (hb : 0 ≤ b)
    (hm : ∀ i j, |(∫ z, pureScore M A s z i * pureScore M A s z j ∂noise (R × ι × κ)) -
      (if s i = s j then Coordinate.comparison M (A i) (A j) else 0)| ≤ b)
    (hv : ∀ i j, Var[pureGamma M A s i j; noise (R × ι × κ)] ≤ v)
    (hη : 0 < η) :
    eventTV (smoothLaw ((noise (R × ι × κ)).map (pureScore M A s)) η)
      (smoothLaw ((noise (comparisonIndex ι R M)).map (comparisonGaussian M A s)) η) ≤
      (b + Real.sqrt v) * (Fintype.card I : ℝ) ^ 2 / η ^ 2 := by
  apply pureScore_smooth_tv M A s (add_nonneg hb (Real.sqrt_nonneg v)) _ hη
  exact fun i j => scoreGamma_abs_error M (fun i => (A i).c) (fun i => (A i).H)
    (replicateEmbedding s) i j (hm i j) (hv i j)

end
end GraphClustering.Cycle
