module

public import TrialBase
public import GraphRandomBase
public import GraphRule
public import ReplicateGraphForms

/-! The raw one-network observation, independent search seed and the
conditional experiment used to analyze each trial. The same fresh matrix
is reused at every level. Only the Gaussian starting vector changes. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
namespace GraphClustering.TrialSearch

open MeasureTheory ProbabilityTheory Real Degree LocalLaw Inference
open scoped Classical ENNReal

abbrev Slot (ℓ n : ℕ) := Fin (n+1) × CandidateNet.Index ℓ n
abbrev Raw (n p : ℕ) := GraphSample.Data 1 n p
abbrev TrialRandom (ℓ n p : ℕ) := Angular.Data n p × (Slot ℓ n → Probe.E p)
abbrev Extra (ℓ n p : ℕ) := Angular.Data n p × TrialRandom ℓ n p

abbrev Seed (ℓ n p k : ℕ) (B₂ : ℝ) :=
  GraphSample.BitPosterior.Bits 1 n × GraphRandom.Code n B₂ k × TrialRandom ℓ n p

abbrev Base (ℓ n p k : ℕ) (B₂ : ℝ) :=
  GraphSample.Source n p ℓ × GraphRandom.Code n B₂ k

abbrev View (ℓ n p k : ℕ) (B₂ : ℝ) :=
  (Graph n × (Fin n → Fin ℓ)) × GraphRandom.Code n B₂ k × Extra ℓ n p

def randomLaw (ℓ n p : ℕ) : Measure (TrialRandom ℓ n p) :=
  (stdGaussian (Angular.Data n p)).prod (Measure.pi fun _ => stdGaussian (Probe.E p))

def extraLaw (ℓ n p : ℕ) : Measure (Extra ℓ n p) :=
  (stdGaussian (Angular.Data n p)).prod (randomLaw ℓ n p)

def seedLaw (ℓ n p k : ℕ) (B₂ : ℝ) : Measure (Seed ℓ n p k B₂) :=
  (GraphSample.BitPosterior.law 1 n).prod ((GraphRandom.one n B₂ k).prod (randomLaw ℓ n p))

instance randomLaw_prob (ℓ n p : ℕ) : IsProbabilityMeasure (randomLaw ℓ n p) := by
  unfold randomLaw
  infer_instance

instance extraLaw_prob (ℓ n p : ℕ) : IsProbabilityMeasure (extraLaw ℓ n p) := by
  unfold extraLaw
  infer_instance

instance seedLaw_prob (ℓ n p k : ℕ) (B₂ : ℝ) :
    IsProbabilityMeasure (seedLaw ℓ n p k B₂) := by
  unfold seedLaw
  infer_instance

variable {ℓ n p k : ℕ} {B₂ : ℝ}

def attenuated (σ : ℝ) (Y G : Angular.Data n p) : Probe.Rect n p :=
  Probe.matrix (√(√σ) • Y + √(1-√σ) • G)

theorem measurable_attenuated {Ω : Type} [MeasurableSpace Ω] (σ : ℝ)
    {Y G : Ω → Angular.Data n p} (hY : Measurable Y) (hG : Measurable G) :
    Measurable (fun z => attenuated σ (Y z) (G z)) :=
  Probe.matrix_continuous.measurable.comp
    ((hY.const_smul (√(√σ))).add (hG.const_smul (√(1-√σ))))

def features (P : Population ℓ) (d : Base ℓ n p k B₂) (z : Extra ℓ n p) : Angular.Data n p :=
  z.1 + Likelihood.signal P d.1.1 d.1.2.1.1 d.1.2.2

def display (P : Population ℓ) (d : Base ℓ n p k B₂) (z : Extra ℓ n p) : View ℓ n p k B₂ :=
  (d.1.2.1.2, d.2, features P d z, z.2)

def spike (P : Population ℓ) (d : Base ℓ n p k B₂) (σ : ℝ) : Probe.Spike n p :=
  Replicate.spike (P.ν * √σ) (Replicate.graphX d.1.2.1.1 d.1.2.2) d.1.1

variable [NeZero ℓ]

def baseLaw (F : Classes ℓ) (P : Population ℓ) (n p k : ℕ) (B₂ : ℝ) :
    Measure (Base ℓ n p k B₂) :=
  (GraphSample.fitted F P n p).prod (GraphRandom.one n B₂ k)

instance baseLaw_prob (F : Classes ℓ) (P : Population ℓ) (n p k : ℕ) (B₂ : ℝ)
    [IsProbabilityMeasure (Path.Basis.walkLaw P (CandidateNet.fit F) (n := n))] :
    IsProbabilityMeasure (baseLaw F P n p k B₂) := by
  unfold baseLaw GraphSample.fitted
  infer_instance

def complete (F : Classes ℓ) (a : Raw n p × Seed ℓ n p k B₂) : View ℓ n p k B₂ :=
  ((GraphSample.BitPosterior.complete F (a.1,a.2.1)).1 0, a.2.2.1, a.1.2 0, a.2.2.2)

theorem measurable_complete (F : Classes ℓ) :
    Measurable (complete (n := n) (p := p) (k := k) (B₂ := B₂) F) := by
  have hm : Measurable (fun a : Raw n p × Seed ℓ n p k B₂ => (a.1,a.2.1)) :=
    measurable_fst.prodMk measurable_snd.fst
  have h := (GraphSample.BitPosterior.measurable_complete F).comp hm
  exact (((measurable_pi_apply 0).comp h.fst).prodMk
    (measurable_snd.snd.fst.prodMk (((measurable_pi_apply 0).comp measurable_fst.snd).prodMk
      measurable_snd.snd.snd)))

end GraphClustering.TrialSearch
end
