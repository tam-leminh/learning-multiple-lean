module

public import CouplingLift

/-! Gaussian perturbation bound for all coordinates, without any independence requirement between the two sides. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Cycle
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Coupling

variable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
variable {I : Type} [Fintype I] {η u : ℝ}


theorem normal_tail (hu : 0 ≤ u) :
    (gaussianReal 0 1).real {x | u ≤ x} ≤ exp (-(u^2)/2) := by
  have h := measure_ge_le_exp_mul_mgf (X := id) u hu
    (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) u)
  rw [mgf_gaussianReal HasLaw.id,← exp_add] at h
  refine h.trans_eq (congrArg Real.exp ?_)
  norm_num
  ring

theorem normal_two (hu : 0 ≤ u) :
    (gaussianReal 0 1).real {x | u < |x|} ≤ 2 * exp (-(u^2)/2) := by
  have hl : HasLaw (fun x => -x) (gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨by fun_prop,by rw [gaussianReal_map_neg,neg_zero]⟩
  refine (measureReal_mono (show {x : ℝ | u < |x|} ⊆ {x | u ≤ x} ∪ {x | u ≤ -x} from ?_)).trans
    ((measureReal_union_le _ _).trans ?_)
  · intro x hx
    exact (le_max_iff.mp ((show u < |x| from hx).le.trans_eq abs_eq_max_neg))
  rw [hl.measureReal_eq (p := fun x => u ≤ x) measurableSet_Ici,two_mul]
  exact add_le_add (normal_tail hu) (normal_tail hu)

theorem finite_union {μ : Measure α} [IsProbabilityMeasure μ] {E : I → Set α} {R : ℝ}
    (h : ∀ i, μ.real (E i) ≤ R) :
    μ.real {x | ∃ i, x ∈ E i} ≤ Fintype.card I * R := by
  rw [show {x | ∃ i, x ∈ E i} = ⋃ i, E i by ext; simp]
  refine (measureReal_iUnion_fintype_le _).trans ?_
  simpa using sum_le_sum (s := univ) fun i _ => h i

def large (η u : ℝ) (x : I → ℝ) := ∃ i, u/(3*η) < |x i|

theorem large_meas (I : Type) [Fintype I] (η u : ℝ) :
    MeasurableSet {x : I → ℝ | large η u x} := by
  simp only [large,Set.ofPred_exists]
  exact MeasurableSet.iUnion fun i =>
    measurableSet_lt measurable_const (continuous_abs.measurable.comp (measurable_pi_apply i))

theorem perturbation (I : Type) [Fintype I] (hη : 0 < η) (hu : 0 < u) :
    (smoothNoise I).real {x | large η u x} ≤
      Fintype.card I * (2 * exp (-(u^2)/(18*η^2))) := by
  refine finite_union (E := fun i => {x : I → ℝ | u/(3*η) < |x i|}) fun i => ?_
  have hl : HasLaw (Function.eval i) (gaussianReal 0 1) (smoothNoise I) := by
    refine ⟨(measurable_pi_apply _).aemeasurable,?_⟩
    simp [smoothNoise,Measure.pi_map_eval]
  have ht := hl.measureReal_eq (p := fun y => u/(3*η) < |y|)
    (measurableSet_lt measurable_const continuous_abs.measurable)
  refine ht.le.trans ((normal_two (show 0 ≤ u/(3*η) by positivity)).trans_eq ?_)
  congr 2
  field_simp
  ring

end GraphClustering.Coupling
end
