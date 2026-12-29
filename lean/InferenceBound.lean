module

public import InferenceEstimators

/-! A uniform bound for the supremum over all estimators in the unreduced experiment. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Replicate GraphClustering.Interval GraphClustering.Few
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Inference

variable {Θ Ω : Type} [MeasurableSpace Θ] [MeasurableSpace Ω] {μ : Measure Θ}
variable {c : Θ → ℝ} {ν : Θ → Measure Ω} {e a u : ℝ}
variable {G X : Type} [MeasurableSpace G] [MeasurableSpace X] {m n p : ℕ}
variable {P : Θ → Experiment G X n p} {q : Measure G} {b r l A : ℝ}
variable {t : Probe.Design b (probeTolerance r)} {κ : ℕ → ℝ}


def dataLaw (P : Θ → Experiment G X n p) (m : ℕ) (x : Θ) :=
  (sampling (P x) m).map (observe (P x))

theorem prob_sample (h : Process P) (m : ℕ) (x : Θ) :
    IsProbabilityMeasure (sampling (P x) m) := by
  have := h.prob x
  unfold sampling iid
  infer_instance

theorem prob_law (h : Process P) (m : ℕ) (x : Θ) :
    IsProbabilityMeasure (dataLaw P m x) := by
  have := prob_sample h m x
  exact ⟨by rw [dataLaw,Measure.map_apply mobserve MeasurableSet.univ,
    Set.preimage_univ,measure_univ]⟩

theorem mlaw (h : Process P) (m : ℕ) : Measurable (dataLaw P m) := by
  let _ := prob_sample h m
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have he : MeasurableSet {v : Θ × Draw G X m n p | observe (P v.1) v.2 ∈ s} :=
    (h.mview m) hs
  convert mintegral (h.msamples m) (measurable_one.indicator he) using 1
  funext x
  rw [dataLaw,Measure.map_apply mobserve hs,← lintegral_indicator_one (mobserve hs)]
  exact lintegral_congr fun z => by simp [Set.indicator]

theorem best_bound [IsProbabilityMeasure μ]
    (h : Small μ q P c m t l A κ e a u) (hc : Measurable c) (he : 0 < e) :
    best μ (dataLaw P m) c e ≤ penalty a u := by
  have hi (x : Θ) : MeasurableSet (event (P x) m t l A κ) :=
    h.event_meas.preimage (measurable_prodMk_left (x := x))
  let _ := prob_sample h.process m
  let _ := h.reference_prob
  refine iSup_le fun f => ?_
  exact estimator_bound (M := fun x => sampling (P x) m)
    (obs := fun x => observe (P x)) hi (fun _ => mobserve) h.density_meas hc he h.density
    h.loss_meas h.excluded (IntervalPartition.shifted 0 he)
    (h.moments _ _) f.random f.measurable

end GraphClustering.Inference
end
