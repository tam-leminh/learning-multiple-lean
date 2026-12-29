module

public import ProbePast
public import ProbeScalar

/-! Experiments with arbitrary independent starting vectors and a deterministic matrix shift. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real InnerProductSpace ContinuousLinearMap
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Probe

variable {n p i : ℕ}


abbrev Sample (n p : ℕ) := E p × Rect n p
abbrev StepFn (n p : ℕ) := ℕ → Hist n p → Hist n p → ℝ

structure Start (p : ℕ) where
  ρ : Measure (E p)
  prob : IsProbabilityMeasure ρ
  unit : ∀ᵐ e ∂ρ, ‖e‖ = 1

instance (e : Start p) : IsProbabilityMeasure e.ρ := e.prob

def fixed (e : E p) (h : ‖e‖ = 1) : Start p := ⟨Measure.dirac e,inferInstance,by simpa⟩

def sample (n : ℕ) (e : Start p) := e.ρ.prod (noise (Fin n) (Fin p))

instance (e : Start p) : IsProbabilityMeasure (sample n e) := by unfold sample; infer_instance

structure Trial (n p : ℕ) where
  K : Op n
  X : Rect n p
  start : Start p

def Trial.law (d : Trial n p) := sample n d.start
instance (d : Trial n p) : IsProbabilityMeasure d.law := by unfold Trial.law; infer_instance

def Trial.state (d : Trial n p) (i : ℕ) (z : Sample n p) :=
  run d.K (z.2 + d.X) z.1 i
def Trial.value (d : Trial n p) (g : StepFn n p) (i : ℕ) (z : Sample n p) :=
  g i (d.state i z) (d.state (i+1) z)

def StepMeasurable (g : StepFn n p) := ∀ i, Measurable (Function.uncurry (g i))

theorem Trial.mstate (d : Trial n p) (i : ℕ) : Measurable (d.state i) :=
  mrun measurable_const (measurable_snd.add measurable_const) measurable_fst i

theorem Trial.mvalue (d : Trial n p) {g : StepFn n p} (hg : StepMeasurable g) (i : ℕ) :
    Measurable (d.value g i) := (hg i).comp ((d.mstate i).prodMk (d.mstate (i+1)))

theorem Trial.start_unit (d : Trial n p) : ∀ᵐ z ∂d.law, ‖z.1‖ = 1 := by
  exact (Measure.quasiMeasurePreserving_fst.ae d.start.unit)

theorem Trial.step (d : Trial n p) (i : ℕ) (f : Hist n p → Hist n p → ℝ≥0∞)
    (hf : Measurable (Function.uncurry f)) (hi : i < n) (hj : i < p) :
    (∫⁻ z, f (d.state i z) (d.state (i+1) z) ∂d.law) =
      ∫⁻ z, ∫⁻ x, ∫⁻ y, f (d.state i z) (draw d.K d.X i (d.state i z) x y)
        ∂stdGaussian (E p) ∂stdGaussian (E n) ∂d.law := by
  have h := expose_random d.K d.X d.start.ρ d.start.unit hi hj
    (fun s => f (past i s) s) (hf.comp ((mpast i).prodMk measurable_id))
  simpa only [average,past_prefix _ _ _ (Nat.le_succ _),past_draw _ _ _ _ _ (le_refl _),
    past_run,Trial.law,sample,Trial.state] using h

end GraphClustering.Probe
end
