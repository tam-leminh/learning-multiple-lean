module

public import ProbeSignals

/-! The centered block statistic with predictable stopping. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real InnerProductSpace ContinuousLinearMap
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Probe

variable {n p i : ℕ}
variable (d : Regime n p)


def activePart (g : StepFn n p) : StepFn n p :=
  fun i s z => if Active d i s then g i s z else 0

theorem mactivePart {g : StepFn n p} (hg : StepMeasurable g) :
    StepMeasurable (activePart d g) :=
  fun i => Measurable.ite (mactive d measurable_fst i) (hg i) measurable_const

def residual (i : ℕ) (s z : Hist n p) := score d.K i s z - drift d.a d.K i s

theorem mresidual : StepMeasurable (residual d) :=
  fun i => (score_measurable d.K i).sub (mdrift d.a d.K measurable_fst i)

theorem Regime.shift : 6*d.L^2*d.r ≤ 1 := by
  have h : d.r ≤ √d.r := by
    nlinarith [d.rsmall,d.rpos,Real.sq_sqrt d.rpos.le, Real.sqrt_nonneg d.r]
  calc
    _ ≤ 6*d.L^2*1*√d.r := by rw [mul_one]; gcongr
    _ ≤ 6*d.L^2*d.D*√d.r := by gcongr; exact d.Dbig
    _ ≤ _ := d.rshift

theorem Active.linear {d : Regime n p} {s : Hist n p} (h : Active d i s) (hs : Ready i s) :
    ‖(2*d.a.left*align d.a i s) • compK d.K i s d.a.s‖ ≤ 1 := by
  rw [norm_smul, Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have hl := d.Lpos
  have hr := d.rpos
  calc
    _ ≤ 2*d.L*(3*d.r)*d.L := by gcongr; exact d.left; exact h.primary.1; exact h.fs hs
    _ = 6*d.L^2*d.r := by ring
    _ ≤ _ := d.shift

theorem stopped_energy (e : Start p) {J : Finset ℕ} (hJ : J ⊆ range d.m)
    {u : ℝ} (hu : 0 < u) :
    (trial d e).law {z | u*J.card*d.r^2 ≤
      |∑ k ∈ J, (trial d e).value (activePart d (residual d)) k z|} ≤
      2 * ex (-energyRate d.L u*n*J.card*d.r^4) := by
  apply energy_tail _ (mactivePart d (mresidual d)) d.nbig.le d.pbig.le hJ d.Lpos hu
    d.rpos d.ratio
  intro i _ s hs
  by_cases h : Active d i s
  · have hop := small_clipped d.op d.rpos d.rsmall d.Lpos d.Dpos d.rscale
    obtain ⟨hF,ht,hB⟩ := compressed_form d.symm d.second d.Lpos hop hs
    refine Or.inr ⟨_,_,hF,h.linear hs,ht,hB,fun x y => ?_⟩
    rw [activePart,ite_eq_left h]
    exact spike_score d.a d.K i s d.npos d.ppos d.symm x y
  · exact Or.inl (fun _ _ => ite_eq_right h)

end GraphClustering.Probe
end
