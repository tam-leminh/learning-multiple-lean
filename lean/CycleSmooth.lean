module

public import CycleSmoothBounds
public import Mathlib.MeasureTheory.Measure.Regular

/-!
Appendix P, Lean Lemma 22(iii), end of Step 5. A comparison on smooth tests
implies a total variation bound for the two Gaussian convolutions. The
test sets used for differentiation are compact. Inner regularity extends
the bound to every Borel set, including unbounded sets.
-/

@[expose] public section

open MeasureTheory

namespace GraphClustering.Cycle
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The test function estimate obtained after integrating the interpolation
derivative. The factors controlling the first derivatives need only be finite. -/
def HessianComparison (μ ν : Measure (ι → ℝ)) (A : ℝ) : Prop :=
  ∀ φ : (ι → ℝ) → ℝ, ContDiff ℝ 2 φ → (∀ x, |φ x| ≤ 1) →
    (∃ L : ℝ, ∀ i x, |coordDeriv i φ x| ≤ L) →
    ∀ B : ℝ, 0 ≤ B → (∀ i j x, |coordDeriv j (coordDeriv i φ) x| ≤ B) →
      |(∫ x, φ x ∂μ) - ∫ x, φ x ∂ν| ≤ A * B

omit [DecidableEq ι] in
private theorem one_sided_from_compact {μ ν : Measure (ι → ℝ)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ K, IsCompact K → μ.real K - ν.real K ≤ B)
    {s : Set (ι → ℝ)} (hs : MeasurableSet s) : μ.real s - ν.real s ≤ B := by
  by_contra! hbad
  have hpos := add_nonneg (measureReal_nonneg (μ := ν) (s := s)) hB
  have hlt : ENNReal.ofReal (ν.real s + B) < μ s :=
    (ENNReal.ofReal_lt_iff_lt_toReal hpos (measure_ne_top μ s)).mpr
      (show ν.real s + B < μ.real s by linarith)
  obtain ⟨K, hK, hc, hk⟩ := hs.exists_lt_isCompact_of_ne_top (measure_ne_top μ s) hlt
  have hgap : ν.real s + B < μ.real K :=
    (ENNReal.ofReal_lt_iff_lt_toReal hpos (measure_ne_top μ K)).mp hk
  linarith [h K hc, measureReal_mono (μ := ν) hK]

variable {μ ν : Measure (ι → ℝ)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- Comparison on all Borel sets after adding independent Gaussian noise. -/
theorem smoothLaw_set_bound {A η : ℝ} (hA : 0 ≤ A) (hη : 0 < η)
    (h : HessianComparison μ ν A) {s : Set (ι → ℝ)} (hs : MeasurableSet s) :
    |(smoothLaw μ η).real s - (smoothLaw ν η).real s| ≤ 2 * A / η ^ 2 := by
  have hc (K : Set (ι → ℝ)) (hK : IsCompact K) :
      |(smoothLaw μ η).real K - (smoothLaw ν η).real K| ≤ 2 * A / η ^ 2 := by
    rw [smoothLaw_real μ hη hK.measurableSet, smoothLaw_real ν hη hK.measurableSet,
      mul_comm 2, mul_div_assoc]
    exact h (smoothTest η K) (smoothTest_contDiff η hK.isBounded)
      (fun x => smoothTest_abs_le_one hη x hK.measurableSet)
      ⟨1 / η, coordDeriv_smoothTest_bound hη hK.isBounded hK.measurableSet⟩ _ (by positivity)
      (coordDeriv_twice_smoothTest_bound hη hK.isBounded hK.measurableSet)
  apply abs_sub_le_iff.mpr
  exact ⟨one_sided_from_compact (by positivity)
      (fun K hK => (abs_sub_le_iff.mp (hc K hK)).1) hs,
    one_sided_from_compact (by positivity)
      (fun K hK => (abs_sub_le_iff.mp (hc K hK)).2) hs⟩

/-- Total variation in the probability convention, taking the supremum of
absolute probability differences over Borel sets. -/
def eventTV {X : Type*} [MeasurableSpace X] (P Q : Measure X) : ℝ :=
  ⨆ s : {s : Set X // MeasurableSet s}, |P.real s.val - Q.real s.val|

/-- The smoothing implication in (60), with A absorbing the dimension and
the approximation error in the smooth test comparison. -/
theorem smoothLaw_tv_bound {A η : ℝ} (hA : 0 ≤ A) (hη : 0 < η)
    (h : HessianComparison μ ν A) :
    eventTV (smoothLaw μ η) (smoothLaw ν η) ≤ 2 * A / η ^ 2 := by
  have : Nonempty {s : Set (ι → ℝ) // MeasurableSet s} := ⟨∅, MeasurableSet.empty⟩
  exact ciSup_le fun s => smoothLaw_set_bound hA hη h s.property

/-- Specialization to the coefficient C q² a from the interpolation argument. -/
theorem cycle_smooth_tv {C a η : ℝ} (hC : 0 ≤ C) (ha : 0 ≤ a) (hη : 0 < η)
    (h : HessianComparison μ ν (C * (Fintype.card ι : ℝ) ^ 2 * a)) :
    eventTV (smoothLaw μ η) (smoothLaw ν η) ≤ 2 * C * (Fintype.card ι : ℝ) ^ 2 * a / η ^ 2 := by
  simpa only [mul_assoc] using smoothLaw_tv_bound (by positivity) hη h

end
end GraphClustering.Cycle
