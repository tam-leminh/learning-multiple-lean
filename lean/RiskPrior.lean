module

public import RiskRestricted
public import ArcPrior

/-! From the restricted experiment to a lower bound on the integrated probability of failure. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Replicate GraphClustering.Interval GraphClustering.Few GraphClustering.Inference GraphClustering.Cycle
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.BoundaryRisk

variable {m n p j J d : ℕ}
variable {b a T A C c B R F H K V W D Δ ε η ξ r L u : ℝ}
variable {Θ Ω ι G X : Type} [MeasurableSpace Θ] [MeasurableSpace Ω] [MeasurableSpace G]
variable [MeasurableSpace X] {P : Θ → Experiment G X n p} {q : Measure G}
variable {μ : Measure Θ} {v : Θ → ℝ} {gap : Θ → Θ → ℝ} {κ : ℕ → ℝ}
variable {t : Probe.Design B (probeTolerance r)} {γ : ℝ}


theorem penalty_rate (hT : 0 < T) (hc : 0 < c) (hct : c ≤ √T) :
    Few.penalty (1 - c/√T) (c^2/16/T) = ENNReal.ofReal (1 - c/2/√T) := by
  have ht : 0 ≤ 1 - c/√T := sub_nonneg.mpr ((div_le_one (by positivity)).mpr hct)
  have he : (4* (c^2/16/T)) ^ (1/(2:ℝ)) = c/2/√T := by
    rw [← Real.sqrt_eq_rpow,show 4*(c^2/16/T) = (c/2)^2/T by ring,
      Real.sqrt_div (by positivity),Real.sqrt_sq (by positivity)]
  unfold Few.penalty
  rw [show (4:ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,← ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),he,
    ← ENNReal.ofReal_add (by positivity) ht]
  congr 1
  ring

theorem integrated [IsProbabilityMeasure μ] {ν : Θ → Measure Ω} [∀ x, IsProbabilityMeasure (ν x)]
    (hn : Measurable ν) (hv : Measurable v)
    (h : best μ ν v ε ≤ ENNReal.ofReal (1-ξ)) (hx : 0 ≤ ξ) (hx' : ξ ≤ 1)
    (f : Estimator Ω) :
    ENNReal.ofReal ξ ≤ ∫⁻ x, GraphSample.failure (ν x) f (v x) ε ∂μ := by
  have he : 1 ≤ (∫⁻ x, Inference.chance ν v ε f x ∂μ) +
      ∫⁻ x, GraphSample.failure (ν x) f (v x) ε ∂μ := by
    rw [← lintegral_add_left (chance_meas hn hv ε f)]
    refine le_trans (a := (1:ℝ≥0∞)) (b := ∫⁻ _x, (1:ℝ≥0∞) ∂μ) (by simp) ?_
    apply lintegral_mono
    intro x
    unfold Inference.chance GraphSample.failure
    refine le_trans ?_ (measure_union_le _ _)
    rw [show {w | |f.output w - v x| ≤ ε} ∪ {w | ε < |f.output w - v x|} = Set.univ from
      Set.eq_univ_of_forall fun w => le_or_gt |f.output w - v x| ε,measure_univ]
  apply ENNReal.le_of_add_le_add_left (a := ENNReal.ofReal (1-ξ)) ENNReal.ofReal_ne_top
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr hx') hx,sub_add_cancel,ENNReal.ofReal_one]
  exact he.trans (add_le_add ((chance_le μ ν v ε f).trans h) le_rfl)

theorem small_failure [IsProbabilityMeasure μ] [Fintype G] [MeasurableSingletonClass G]
    (h : Few.Small μ q P v m t 1 A κ ε (1-c/√T) (c^2/16/T))
    (hv : Measurable v) (he : 0 < ε) (hT : 0 < T) (hc : 0 < c) (hct : c ≤ √T)
    (f : Estimator (View G m n p)) :
    ENNReal.ofReal (c/2/√T) ≤ ∫⁻ x, GraphSample.failure (dataLaw P m x) f (v x) ε ∂μ := by
  have : ∀ x, IsProbabilityMeasure (dataLaw P m x) := prob_law h.process m
  have hb := (best_bound h hv he).trans_eq (penalty_rate hT hc hct)
  exact integrated (mlaw h.process m) hv hb (by positivity)
    ((div_le_one (by positivity)).mpr (by linarith)) f

end GraphClustering.BoundaryRisk
end
