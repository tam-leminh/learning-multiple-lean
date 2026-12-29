module

public import GraphObserve

/-! The law of a single observed graph and feature matrix. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset Real MeasureTheory ProbabilityTheory
open GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.PairTest GraphClustering.Replicate
open scoped ENNReal
namespace GraphClustering.LoadingPath

variable {ℓ n p m : ℕ}

abbrev Obs (n p : ℕ) := Graph n × Angular.Data n p

def oneRead (P : Population ℓ) (v : (Probe.E p × Vertex n ℓ) × Angular.Data n p) : Obs n p :=
  (v.1.2.1.2.1, v.2 + Likelihood.signal P v.1.1 v.1.2.1.1 v.1.2.2)

def oneLaw (P : Population ℓ) (n p : ℕ) :=
  ((Likelihood.drawLaw P n p).prod (stdGaussian (Angular.Data n p))).map (oneRead P)

private theorem measurable_hidden :
    Measurable (fun v : (Probe.E p × Vertex n ℓ) × Angular.Data n p =>
      (v.1.1, v.1.2.1.1, v.1.2.2)) :=
  measurable_fst.fst.prodMk (measurable_fst.snd.fst.fst.prodMk measurable_fst.snd.snd)

private theorem measurable_read_graph :
    Measurable (fun v : (Probe.E p × Vertex n ℓ) × Angular.Data n p => v.1.2.1.2.1) :=
  measurable_fst.snd.fst.snd.fst

private theorem measurable_read_signal (P : Population ℓ) :
    Measurable (fun v : (Probe.E p × Vertex n ℓ) × Angular.Data n p =>
      Likelihood.signal P v.1.1 v.1.2.1.1 v.1.2.2) :=
  by
    have hm := (mgraphSignal P (n := n) (p := p)).comp
      (measurable_hidden (ℓ := ℓ) (n := n) (p := p))
    simp only [Function.comp_def] at hm
    exact hm

theorem measurable_oneRead (P : Population ℓ) :
    Measurable (oneRead (n := n) (p := p) P) := by
  unfold oneRead
  exact (measurable_read_graph (ℓ := ℓ) (n := n) (p := p)).prodMk
    (measurable_snd.add (measurable_read_signal P (n := n) (p := p)))

instance oneLaw_prob (P : Population ℓ) (n p : ℕ)
    [IsProbabilityMeasure (Likelihood.drawLaw P n p)] : IsProbabilityMeasure (oneLaw P n p) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_oneRead P).aemeasurable).mpr inferInstance

end GraphClustering.LoadingPath
end
