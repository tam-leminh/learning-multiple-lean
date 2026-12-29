module

public import ReflectionHit
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-! Null measurability and passage to the limit for the two crossing events. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Reflection


variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {X W : ℝ≥0 → Ω → ℝ} {T s t : ℝ≥0} {n k j : ℕ} {a b : ℝ}


theorem measure_limit [IsFiniteMeasure P] {A : ℕ → Set Ω} {B : Set Ω}
    (ha : ∀ n, NullMeasurableSet (A n) P) (hb : NullMeasurableSet B P)
    (he : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∈ A n ↔ ω ∈ B) :
    Tendsto (fun n => P (A n)) atTop (𝓝 (P B)) := by
  have h := tendsto_lintegral_of_dominated_convergence'
    (F := fun n => (A n).indicator 1) (f := B.indicator 1) (μ := P) 1
    (fun n => aemeasurable_one.indicator₀ (ha n))
    (fun n => Eventually.of_forall fun ω => Set.indicator_le_self _ _ ω)
    (by simp) ?_
  · simpa only [fun n => lintegral_indicator_one₀ (ha n),lintegral_indicator_one₀ hb] using h
  filter_upwards [he] with ω hω
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hω] with n hn
  simp only [Set.indicator,hn]

theorem first_meas (hm : ∀ t, AEMeasurable (X t) P) :
    NullMeasurableSet {ω | First (X · ω) T b n k} P := by
  simp only [First,Set.ofPred_and,Set.ofPred_forall]
  exact (nullMeasurableSet_lt aemeasurable_const (hm _)).inter
    (.iInter fun _ => .iInter fun _ => nullMeasurableSet_le (hm _) aemeasurable_const)

theorem cross_meas (hm : ∀ t, AEMeasurable (X t) P) :
    NullMeasurableSet {ω | Cross (X · ω) T b n} P := by
  simp only [Cross,Set.ofPred_exists,Set.ofPred_and]
  exact .iUnion fun k => .inter (by by_cases hk : k ≤ n <;> simp [hk]) (first_meas hm)

theorem higher_meas (hm : ∀ t, AEMeasurable (X t) P) :
    NullMeasurableSet {ω | Higher (X · ω) T b n} P := by
  simp only [Higher,Set.ofPred_exists,Set.ofPred_and]
  exact .iUnion fun k => .inter (by by_cases hk : k ≤ n <;> simp [hk])
    ((first_meas hm).inter (nullMeasurableSet_lt (hm _) (hm _)))

end GraphClustering.Reflection
end
