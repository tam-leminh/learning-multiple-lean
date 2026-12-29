module

public import ReplicateExperiment
public import ReplicateGraphForms

/-! One measurable initial restriction per graph law and its full conditional test guarantee. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.PairTest GraphClustering.Reference GraphClustering.Probe GraphClustering.Angular GraphClustering.Likelihood
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Replicate

variable {m n p : ℕ}
variable {ℓ : ℕ} {δ T δ₀ B₀ B₁ B₂ D d b C η ε A W l c₀ : ℝ}
variable {P Q : Population ℓ} {U V : Set (Vertex n ℓ)} [NeZero ℓ]

def graphBound (b δ T D : ℝ) :=
  max (max (max 4 b) (8*profileBound δ T)) (2+Path.momentCap D (1/2))

theorem graph_limits (b δ T D : ℝ) :
    4 ≤ graphBound b δ T D ∧ b ≤ graphBound b δ T D ∧
    8*profileBound δ T ≤ graphBound b δ T D ∧ 2+Path.momentCap D (1/2) ≤ graphBound b δ T D := by
  unfold graphBound
  exact ⟨le_max_of_le_left (le_max_of_le_left (le_max_left _ _)),
    le_max_of_le_left (le_max_of_le_left (le_max_right _ _)),
    le_max_of_le_left (le_max_right _ _),le_max_right _ _⟩

def graphSet (P : Population ℓ) (n : ℕ) (δ T B₁ B₂ D d ε : ℝ) :=
  chosen P δ T (Likelihood.tolerance δ T ε) (matrixEvent P n B₁ B₂ D d)

theorem graphSet_meas (P : Population ℓ) (n : ℕ) (δ T B₁ B₂ D d ε : ℝ) :
    MeasurableSet (graphSet P n δ T B₁ B₂ D d ε) := by
  unfold graphSet chosen
  split
  · rename_i h
    exact (Path.Basis.walkSuccess_measurable P (fun _ : Graph n => P.η) B₁ B₂ 4 (1/2) D d).inter
      (empirical_measurable h (Likelihood.tolerance δ T ε))
  · exact MeasurableSet.empty

def graphExperiment (P : Population ℓ) (n p : ℕ) (δ T B₁ B₂ D d ε : ℝ) :
    Experiment (Visible n ℓ) (Hidden n p ℓ) n p where
  context := graphContext P n
  model := network P (graphSet_meas P n δ T B₁ B₂ D d ε) (radius ε) p
  source := graphSource P n p
  gate := graphEvent (graphSet P n δ T B₁ B₂ D d ε) (radius ε) p
  H := graphH P B₂

def graphErrorBound (D d C : ℝ) := 2*(Path.signalFactor D (1/2)*d)+2*C

theorem graph_error (hD : 0 < D) (hd : 0 < d) (hC : 0 < C) (hn : 0 < n) :
    0 ≤ graphErrorBound D d C ∧ graphError D d C n ≤ graphErrorBound D d C * Path.scale n := by
  have hu := mul_le_mul_of_nonneg_left (scale_floor hn) hC.le
  refine ⟨by unfold graphErrorBound Path.signalFactor; positivity,?_⟩
  unfold graphError graphErrorBound
  rw [div_eq_mul_inv C]
  linarith only [hu]


variable {t : Design (graphBound b δ T D) (probeTolerance (δ/4))} [NeZero m]


theorem graph_keep {h : Range P δ T}
    (hu : Guarantee h (matrixEvent P n B₁ B₂ D d) (graphSet P n δ T B₁ B₂ D d (η/m)) (η/m) C p)
    (hp : P.B ≤ B₁) (hη : 0 < η) (hη' : η < 1)
    (hr : Large δ T (Likelihood.tolerance δ T (η/m)) n) (hd : C/√n ≤ 1/2)
    (ht : TestGuarantee t) (ha : LargeA t m A) (hs : Side n p (graphBound b δ T D))
    (hlog : 1 ≤ log n) (l : ℝ) :
    Experiment.Kept (graphExperiment P n p δ T B₁ B₂ D d (η/m)) m t l A η := by
  refine keep (P := graphExperiment P n p δ T B₁ B₂ D d (η/m))
    (probContext P n) hη hη' (initial25 hr hu) ?_ l ha ht hs hlog
  intro o x hx
  change (o,x) ∈ graphEvent (graphSet P n δ T B₁ B₂ D d (η/m)) (radius (η/m)) p at hx
  refine ⟨?_,graph_dir hu hd hx⟩
  rcases o with _|⟨g,u⟩
  · exact False.elim hx
  have hv : ((x.2.1,g,u),x.2.2) ∈ graphSet P n δ T B₁ B₂ D d (η/m) := hx.2
  exact (graph_mixed h.self hp (hu.subset hv)).1

theorem graph_conclude (h : Partners P Q δ T) (hp : P.B ≤ B₁)
    (hu : Guarantee h.left (matrixEvent P n B₁ B₂ D d) (graphSet P n δ T B₁ B₂ D d ε) ε C p)
    (hv : Guarantee h.right (matrixEvent Q n B₁ B₂ D d) (graphSet Q n δ T B₁ B₂ D d ε) ε C p)
    (hc : Likelihood.Comparison P Q (graphSet P n δ T B₁ B₂ D d ε) (graphSet Q n δ T B₁ B₂ D d ε)
      (radius ε) C (δ/4) p)
    (hr : Ready t m n p (level P) A c₀ C (graphError D d C n) W)
    (hd : C/√n ≤ 1/2) (ht : TestGuarantee t) :
    Conclusion (graphExperiment P n p δ T B₁ B₂ D d ε) (graphExperiment Q n p δ T B₁ B₂ D d ε)
      t m (level P) (gap P Q) (δ/4) C A c₀ W := by
  obtain ⟨hb,_,hb',hm⟩ := graph_limits b δ T D
  exact conclude (P := graphExperiment P n p δ T B₁ B₂ D d ε)
    (Q := graphExperiment Q n p δ T B₁ B₂ D d ε) ht (probContext P n) (same_context h.same n) hr
    (single25 hu.restricted.measurable hv.restricted.measurable hc.toPairBounds)
    (graph_forms h hp hu hv hr.cases.aspect.hn hr.lower hd hb hb' hm)

end GraphClustering.Replicate
end
