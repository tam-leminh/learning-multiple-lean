module

public import InferenceBound

/-! Zero samples convey no information, even with randomization. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Replicate GraphClustering.Interval GraphClustering.Few
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Inference

variable {Θ Ω : Type} [MeasurableSpace Θ] [MeasurableSpace Ω] {μ : Measure Θ}
variable {c : Θ → ℝ} {ν : Θ → Measure Ω} {e a u : ℝ}
variable {gap : Θ → Θ → ℝ} {d : ℕ} {V : ℝ}


theorem empty_best [Subsingleton Ω] [IsProbabilityMeasure μ] [∀ x, IsProbabilityMeasure (ν x)]
    (h : Prior μ c gap d V) (he : 0 < e) (he' : e ≤ 1) :
    best μ ν c e ≤ penalty 0 (V*e) := by
  obtain ⟨x,_⟩ := (Eventually.of_forall (fun _ : Θ => True.intro) : ∀ᵐ _ ∂μ, True).exists
  have hh (y : Θ) : ν y = ν x := by
    ext s _
    rcases s.eq_empty_or_nonempty with hs|hs
    · simp [hs]
    · simp [hs.eq_univ]
  let B := IntervalPartition.shifted 0 he
  have hd : ∀ᵐ y ∂μ, ((ν y).restrict Set.univ).map id =
      (ν x).withDensity (fun _ => 1) := Eventually.of_forall fun y => by simp [hh y]
  refine iSup_le fun f => ?_
  have hb := estimator_bound (Q := ν x) (M := ν) (K := fun _ => 1)
    (D := fun _ => Set.univ) (obs := fun _ => id) (a := 0) (u := V*e)
    (fun _ => MeasurableSet.univ) (fun _ => measurable_id)
    measurable_const h.target he hd (by simp) (by simp)
    B (lemma9_zero h B he he') f.random f.measurable
  simpa only [Measure.map_id,chance] using hb

theorem penalty_zero {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun n => penalty 0 (u n)) atTop (𝓝 0) := by
  simpa using penalty_limit (ξ := 0) (a := fun _ => 0) (by simp) hu

end GraphClustering.Inference
end
