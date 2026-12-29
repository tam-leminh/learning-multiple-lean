module

public import FewKernel

/-! Joint measurability in the residual data and in the weight matrix. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Probe GraphClustering.Angular GraphClustering.Replicate GraphClustering.Cycle GraphClustering.Cycle.Multi
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Few

variable {m n d j p : ℕ} {L b A c₀ l r V C ξ : ℝ} {levels ε : ℕ → ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {k : ℕ} {B R : ℝ} {t : Design b B}


theorem mcycle [NeZero k] {H : Ω → Op n} {Y : Ω → Data n p} (hH : Measurable H)
    (hY : Measurable Y) :
    Measurable fun u => Cycle.cycle k (Replicate.entries (H u)) (noiseMatrix (Y u).ofLp) := by
  simp only [cycle_slots,slotWeight,Multi.W]
  refine Measurable.div_const (measurable_fun_sum _ fun w _ => Measurable.mul ?_ ?_) _
  · change Measurable fun u => slotWeight (Replicate.entries (H u)) w
    unfold slotWeight
    refine measurable_fun_prod _ fun i _ => ?_
    exact (Matrix.measurable_apply.comp (continuous_entries.measurable.comp hH)).mul measurable_const
  · refine measurable_fun_prod _ fun a _ => ?_
    exact (Polynomial.continuous_aeval (A := ℝ)
      (Polynomial.hermite (Multi.degree w univ a))).measurable.comp
        ((measurable_pi_apply a).comp ((WithLp.measurable_ofLp 2 _).comp hY))

theorem mscore_joint {H : Ω → Fin m → Op n} {Y : Ω → ArrayData m n p} (hH : Measurable H)
    (hY : Measurable Y) (j : ℕ) :
    Measurable fun u => Replicate.score (H u) j (Y u) := by
  unfold Replicate.score weightedScore
  refine measurable_fun_sum _ fun i _ => measurable_fun_sum _ fun k hk => ?_
  have : NeZero k := ⟨by have := (mem_Icc.mp hk).1; omega⟩
  exact measurable_const.mul (mcycle (k := k) ((measurable_pi_apply i).comp hH)
    ((measurable_pi_apply i).comp hY))

theorem mclear_joint {H : Ω → Fin m → Op n} {Y : Ω → ArrayData m n p}
    {w : Ω → Fin m → E p} (hH : Measurable H) (hw : Measurable w) (hY : Measurable Y) :
    MeasurableSet {u | Clear t R (H u) (w u) (Y u)} := by
  simp only [Clear,Set.ofPred_forall]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun a =>
    MeasurableSet.iInter fun _ => ?_
  exact (t.observable ((measurable_pi_apply i).comp hH) (mdir ((measurable_pi_apply i).comp hw))
    (matrix_continuous.measurable.comp ((measurable_pi_apply i).comp hY))
    (Replicate.scale R a)).compl

end GraphClustering.Few
end
