module

public import CouplingScores

/-! Markov's inequality at order two, with the same noise in both scores. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Cycle
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Coupling

variable {n M : ℕ} {I σ κ : Type} [Fintype I] [Fintype σ] [Fintype κ]
variable {A : I → Coordinate (Fin n) κ} {s : I → σ} {u C C₀ L η : ℝ}


def difference (M : ℕ) (a : Coordinate (Fin n) κ) (z : Fin n × κ → ℝ) :=
  a.centered M z - weightedScore M a.c a.H (noiseMatrix z)

theorem difference_meas (M : ℕ) (a : Coordinate (Fin n) κ) :
    Measurable (difference M a) := by
  have h : Measurable (fun z : Fin n × κ → ℝ => weightedScore M a.c a.H (noiseMatrix z)) := by
    let F : Unit → Coordinate (Fin n) κ := fun _ => a
    have hh := ((measurable_pi_apply ()).comp (mplain M F (fun _ => ()))).comp
      (show Measurable (fun z : Fin n × κ → ℝ => fun _ : Unit => z) from
        Measurable.of_eval fun _ => measurable_id)
    exact hh
  exact (mcenter M a).sub h

theorem difference_integrable (M : ℕ) (a : Coordinate (Fin n) κ) :
    Integrable (fun z => |difference M a z|^2) (noise (Fin n × κ)) := by
  let _ : IsProbabilityMeasure (noise (Fin n × κ)) := by unfold noise; infer_instance
  have h0 := memLp_weightedScore M a.c a.H (0 : Matrix (Fin n) κ ℝ)
  simp only [add_zero] at h0
  have h : MemLp (difference M a) 2 (noise (Fin n × κ)) :=
    ((memLp_weightedScore M a.c a.H a.offset).sub (memLp_const (weightedMean M a.c a.level))).sub h0
  simp only [sq_abs]
  exact h.integrable_sq

theorem difference_bound (a : Coordinate (Fin n) κ) {v : ℝ} (hu : 0 < u)
    (ha : (∫ z, |difference M a z|^2 ∂noise (Fin n × κ)) ≤ v) :
    (noise (Fin n × κ)).real {z | u/3 < |difference M a z|} ≤ 9*v/u^2 := by
  let _ : IsProbabilityMeasure (noise (Fin n × κ)) := by unfold noise; infer_instance
  have h := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
    (difference_integrable M a) ((u/3)^2)
  have hh : (u/3)^2 * (noise (Fin n × κ)).real {z | u/3 < |difference M a z|} ≤ v :=
    (mul_le_mul_of_nonneg_left (measureReal_mono fun z hz =>
      pow_le_pow_left₀ (by positivity : 0 ≤ u/3) (le_of_lt hz) 2) (sq_nonneg _)).trans (h.trans ha)
  rw [le_div_iff₀ (by positivity)]
  linarith only [hh]

variable [DecidableEq I] [DecidableEq σ] [DecidableEq κ]

theorem mixed_bound (h : ScoreBounds M C C₀ L A s) (hlog : 2 ≤ C₀*log n) (hu : 0 < u) :
    (blocks σ n κ).real (mixed (shifted M A s) (plain M A s) u) ≤
      576 * scoreConstant C * Fintype.card I * cycleError M n L / u^2 := by
  let _ : IsProbabilityMeasure (noise (Fin n × κ)) := by unfold noise; infer_instance
  let E := fun i => {z : Blocks σ n κ | u/3 < |difference M (A i) (z (s i))|}
  have hi (i : I) : (blocks σ n κ).real (E i) ≤
      9 * (2 * (scoreConstant C * 2^5 * cycleError M n L)) / u^2 := by
    have hl := (measurePreserving_eval (fun _ : σ => noise (Fin n × κ)) (s i)).hasLaw
    have hm := hl.measureReal_eq (p := fun z => u/3 < |difference M (A i) z|)
      (measurableSet_lt measurable_const (continuous_abs.measurable.comp (difference_meas M (A i))))
    refine hm.le.trans (difference_bound (A i) hu ?_)
    have hh := h.mixed i 2 (by decide) le_rfl (by simpa using hlog)
    norm_num [difference] at hh ⊢
    exact hh
  exact (finite_union hi).trans_eq (by ring)

end GraphClustering.Coupling
end
