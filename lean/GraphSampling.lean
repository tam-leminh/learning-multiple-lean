module

public import GraphRefresh
public import InferenceLaws

/-! Reordering independent replicates, feature noise and auxiliary uniforms. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.Inference GraphClustering.PairTest GraphClustering.Replicate
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.GraphSample


variable {ℓ n p m : ℕ} [NeZero ℓ] {F : Classes ℓ} {P : Population ℓ}
variable {δ R B A K C D s t l : ℝ} {η : Param ℓ} {x : Graph n} {g : Cube.Given}
variable {α β γ : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]


def shuffle (x : (α × β) × γ) := ((x.1.1,x.2),x.1.2)

theorem shuffle_preserving (μ : Measure α) (ν : Measure β) (ρ : Measure γ)
    [SFinite μ] [SFinite ν] [SFinite ρ] :
    MeasurePreserving shuffle ((μ.prod ν).prod ρ) ((μ.prod ρ).prod ν) := by
  have h₁ := measurePreserving_prodAssoc μ ν ρ
  have h₂ := (MeasurePreserving.id μ).prod (Measure.measurePreserving_swap (μ := ν) (ν := ρ))
  have h₃ := (measurePreserving_prodAssoc μ ρ ν).symm _
  exact h₃.comp (h₂.comp h₁)

theorem iid_map {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure ν]
    {f : α → β} (hf : MeasurePreserving f μ ν) (m : ℕ) :
    MeasurePreserving (fun x i => f (x i)) (iid m μ) (iid m ν) :=
  measurePreserving_pi (fun _ => μ) (fun _ => ν) (fun _ => hf)

theorem iid_pairs {μ : Measure α} {ν : Measure β} {ρ : Measure γ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    {f : α × β → γ} (hf : MeasurePreserving f (μ.prod ν) ρ) (m : ℕ) :
    MeasurePreserving (fun x i => f (x.1 i,x.2 i)) ((iid m μ).prod (iid m ν)) (iid m ρ) := by
  have hp := measurePreserving_arrowProdEquivProdArrow α β (Fin m) (fun _ => μ) (fun _ => ν)
  exact (iid_map hf m).comp (hp.symm _)

abbrev Source (n p ℓ : ℕ) := Probe.E p × Vertex n ℓ

abbrev Sources (m n p ℓ : ℕ) := Fin m → Source n p ℓ

def fitted (F : Classes ℓ) (P : Population ℓ) (n p : ℕ) : Measure (Source n p ℓ) :=
  (stdGaussian (Probe.E p)).prod (Path.Basis.walkLaw P (CandidateNet.fit F))

def replace (F : Classes ℓ) (x : Source n p ℓ × Seed n) : Source n p ℓ :=
  (x.1.1,refresh F (x.1.2,x.2))

theorem original_prob (P : Population ℓ) (p : ℕ) (hδ : 0 < δ) (hη : InBox δ R P.η)
    (hn : 4*R^2/δ ≤ n) : IsProbabilityMeasure (Likelihood.drawLaw P n p) := by
  have hn' : 2*R^2/δ ≤ n := le_trans (div_le_div_of_nonneg_right
    (by nlinarith [sq_nonneg R] : 2*R^2 ≤ 4*R^2) hδ.le) hn
  have := vertexLaw_prob hδ hη P.interaction.le hn' (ν := P.b)
  unfold Likelihood.drawLaw Empirical.law
  infer_instance

theorem replace_preserving (F : Classes ℓ) (p : ℕ) (hδ : 0 < δ) (hη : InBox δ R P.η)
    (hn : 4*R^2/δ ≤ n) :
    MeasurePreserving (replace F) ((Likelihood.drawLaw P n p).prod (coins n))
      (fitted F P n p) := by
  have hn' : 2*R^2/δ ≤ n := le_trans (div_le_div_of_nonneg_right
    (by nlinarith [sq_nonneg R] : 2*R^2 ≤ 4*R^2) hδ.le) hn
  have := vertexLaw_prob hδ hη P.interaction.le hn' (ν := P.b)
  have hf := refresh_preserving F hδ hη hn
  exact ((MeasurePreserving.id (stdGaussian (Probe.E p))).prod hf).comp
    (measurePreserving_prodAssoc _ _ _)

def replaceAll (F : Classes ℓ) (x : Sources m n p ℓ × (Fin m → Seed n)) : Sources m n p ℓ :=
  fun i => replace F (x.1 i,x.2 i)

theorem replaceAll_preserving (F : Classes ℓ) (p m : ℕ) (hδ : 0 < δ) (hη : InBox δ R P.η)
    (hn : 4*R^2/δ ≤ n) [IsProbabilityMeasure (Path.Basis.walkLaw P (CandidateNet.fit F) (n := n))] :
    MeasurePreserving (replaceAll F)
      ((iid m (Likelihood.drawLaw P n p)).prod (iid m (coins n))) (iid m (fitted F P n p)) := by
  have := original_prob P p hδ hη hn
  have hf : IsProbabilityMeasure (fitted F P n p) := by unfold fitted; infer_instance
  exact iid_pairs (replace_preserving F p hδ hη hn) m

end GraphClustering.GraphSample
end
