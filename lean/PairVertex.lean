module

public import PathSwapAverage
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Sampling the vertex variables, graph and auxiliary types for the
common-degree case in Appendix E. The conditional loading laws may have
atoms. Loadings are independent across vertices given the actual types. -/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ENNReal

namespace GraphClustering.PairTest
open Degree

/-- The finite information consists of the true types and signs, the
graph, and the posterior type draws. The last coordinate stores b. -/
abbrev Vertex (n ℓ : ℕ) :=
  ((Fin n → Degree.Label ℓ) × Degree.Graph n × (Fin n → Fin ℓ)) × (Fin n → ℝ)

variable {n ℓ : ℕ}

/-- Conditional product distribution of the b coordinates. -/
def loadingLaw (ν : Fin ℓ → Measure ℝ) (x : Fin n → Label ℓ) : Measure (Fin n → ℝ) :=
  Measure.pi fun i => ν (x i).1

/-- The pre-feature law, before drawing the independent Gaussian direction
and the matrix of entrywise noise. -/
def vertexLaw (n : ℕ) (η : Param ℓ) (τ : ℝ) (ν : Fin ℓ → Measure ℝ) :
    Measure (Vertex n ℓ) :=
  ∑ x : Fin n → Label ℓ, ∑ g : Graph n, ∑ h : Fin n → Fin ℓ,
    ENNReal.ofReal (Path.jointMass η τ x g h) •
      (loadingLaw ν x).map (fun b => ((x, g, h), b))

variable {η : Param ℓ} {τ δ R : ℝ} {ν : Fin ℓ → Measure ℝ}

/-- A measurable event decomposes into its loading sections. -/
theorem vertexLaw_apply {A : Set (Vertex n ℓ)} (hA : MeasurableSet A) :
    vertexLaw n η τ ν A =
      ∑ x, ∑ g, ∑ h, ENNReal.ofReal (Path.jointMass η τ x g h) *
        loadingLaw ν x {b | ((x, g, h), b) ∈ A} := by
  simp only [vertexLaw, sum_apply, smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun g _ =>
    Finset.sum_congr rfl fun h _ => ?_
  rw [Measure.map_apply (by fun_prop) hA]
  rfl

instance loadingLaw_prob [∀ i, IsProbabilityMeasure (ν i)] (x : Fin n → Label ℓ) :
    IsProbabilityMeasure (loadingLaw ν x) := by
  unfold loadingLaw
  infer_instance

variable [∀ i, IsProbabilityMeasure (ν i)]

/-- The model's support restriction holds at every vertex simultaneously. -/
theorem vertexLaw_support (η : Param ℓ) (τ : ℝ)
    (hν : ∀ j, ∀ᵐ b ∂(ν j), b ∈ Set.Icc (0 : ℝ) 2) :
    ∀ᵐ v ∂(vertexLaw n η τ ν), ∀ i, v.2 i ∈ Set.Icc (0 : ℝ) 2 := by
  rw [ae_all_iff]
  intro i
  rw [ae_iff]
  have hm : MeasurableSet {v : Vertex n ℓ | ¬v.2 i ∈ Set.Icc (0 : ℝ) 2} :=
    (((measurable_pi_apply i).comp measurable_snd) measurableSet_Icc).compl
  rw [vertexLaw_apply hm]
  apply Finset.sum_eq_zero
  intro x _
  have hi : ∀ᵐ b ∂(loadingLaw ν x), b i ∈ Set.Icc (0 : ℝ) 2 :=
    (Measure.tendsto_eval_ae_ae (μ := fun j => ν (x j).1) (i := i)).eventually (hν _)
  refine Finset.sum_eq_zero fun g _ => Finset.sum_eq_zero fun h _ => ?_
  exact mul_eq_zero_of_right _ (ae_iff.mp hi)

variable [NeZero ℓ]

private theorem valid_weights (hδ : 0 < δ) (hη : InBox δ R η) (ht : |τ| ≤ 1)
    (hv : ∀ x : Fin n → Label ℓ, ∀ e, edgeRate η τ x e ≤ 1)
    (x : Fin n → Label ℓ) (g : Graph n) (h : Fin n → Fin ℓ) :
    0 ≤ Path.jointMass η τ x g h := by
  refine mul_nonneg (mul_nonneg (Finset.prod_nonneg fun i _ =>
    div_nonneg (hδ.le.trans (hη.weight _)) (by norm_num)) (Finset.prod_nonneg ?_))
    (Finset.prod_nonneg fun i _ => (posterior_pos hδ hη _ _).le)
  intro e _
  unfold coin
  split
  · exact (rate_bounds hδ hη ht x e).1
  · exact sub_nonneg.mpr (hv x e)

omit [NeZero ℓ] in
private theorem event_ofReal
    (hw : ∀ (x : Fin n → Label ℓ) g h, 0 ≤ Path.jointMass η τ x g h)
    {A : Set (Vertex n ℓ)} (hA : MeasurableSet A) :
    vertexLaw n η τ ν A =
      ENNReal.ofReal (Path.Expect (Path.jointMass η τ) fun x g h =>
        (loadingLaw ν x).real {b | ((x,g,h),b) ∈ A}) := by
  rw [vertexLaw_apply hA, Path.Expect]
  have hh (x : Fin n → Label ℓ) (g : Graph n) (h : Fin n → Fin ℓ) :
      0 ≤ Path.jointMass η τ x g h * (loadingLaw ν x).real {b | ((x,g,h),b) ∈ A} :=
    mul_nonneg (hw x g h) measureReal_nonneg
  rw [ENNReal.ofReal_sum_of_nonneg (fun x _ => Finset.sum_nonneg fun g _ =>
    Finset.sum_nonneg fun h _ => hh x g h)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun g _ => Finset.sum_nonneg fun h _ => hh x g h)]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun h _ => hh x g h)]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [ENNReal.ofReal_mul (hw x g h), measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- Normalization for every size at which all conditional edge rates are valid. -/
theorem vertexLaw_valid (hδ : 0 < δ) (hη : InBox δ R η) (ht : |τ| ≤ 1)
    (hv : ∀ x : Fin n → Label ℓ, ∀ e, edgeRate η τ x e ≤ 1) :
    IsProbabilityMeasure (vertexLaw n η τ ν) := by
  constructor
  rw [event_ofReal (valid_weights hδ hη ht hv) MeasurableSet.univ]
  simp only [Path.Expect, Set.mem_univ, Set.ofPred_true, probReal_univ, mul_one,
    Path.jointMass_total hδ hη, ENNReal.ofReal_one]

/-- A sufficient uniform size condition for the enlarged parameter box. -/
theorem vertexLaw_prob (hδ : 0 < δ) (hη : InBox δ R η) (ht : |τ| ≤ 1)
    (hn : 2 * R ^ 2 / δ ≤ n) :
    IsProbabilityMeasure (vertexLaw n η τ ν) := by
  apply vertexLaw_valid hδ hη ht
  exact fun x e => (rate_bounds hδ hη ht x e).2.trans
    (div_le_one_of_le₀ hn (Nat.cast_nonneg _))

/-- The probability of any measurable event under this law is the finite
expectation of its conditional probability given the discrete coordinates. -/
theorem vertexLaw_real (hδ : 0 < δ) (hη : InBox δ R η) (ht : |τ| ≤ 1)
    (hn : 2 * R ^ 2 / δ ≤ n) {A : Set (Vertex n ℓ)} (hA : MeasurableSet A) :
    (vertexLaw n η τ ν).real A =
      Path.Expect (Path.jointMass η τ) fun x g h =>
        (loadingLaw ν x).real {b | ((x,g,h),b) ∈ A} := by
  have hw := Path.jointMass_nonneg hδ hη ht hn
  rw [measureReal_def, event_ofReal hw hA, ENNReal.toReal_ofReal]
  exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun g _ =>
    Finset.sum_nonneg fun h _ => mul_nonneg (hw x g h) measureReal_nonneg

/-- For events that do not inspect the loadings, marginalization gives the
expectation used for the finite graph and posterior draws in Appendix N. -/
theorem vertexLaw_discrete (hδ : 0 < δ) (hη : InBox δ R η) (ht : |τ| ≤ 1)
    (hn : 2 * R ^ 2 / δ ≤ n)
    (A : Set ((Fin n → Label ℓ) × Graph n × (Fin n → Fin ℓ))) :
    (vertexLaw n η τ ν).real (Prod.fst ⁻¹' A) =
      Path.Expect (Path.jointMass η τ) fun x g h => Set.indicator A (fun _ => 1) (x,g,h) := by
  have hA : MeasurableSet A := Set.Finite.measurableSet (Set.toFinite A)
  rw [vertexLaw_real hδ hη ht hn (measurable_fst hA)]
  unfold Path.Expect
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun g _ =>
    Finset.sum_congr rfl fun h _ => ?_
  by_cases hx : (x,g,h) ∈ A <;> simp [hx]

/-- Removing the labels, auxiliary types and loadings recovers the graph
law used in the degree-only test. -/
theorem vertexLaw_graph (hδ : 0 < δ) (hη : InBox δ R η) (ht : |τ| ≤ 1)
    (hn : 2 * R ^ 2 / δ ≤ n) (A : Set (Graph n)) :
    (vertexLaw n η τ ν).real {v | v.1.2.1 ∈ A} =
      graphAvg η τ (Set.indicator A (fun _ => 1)) := by
  let E : Set ((Fin n → Label ℓ) × Graph n × (Fin n → Fin ℓ)) := {z | z.2.1 ∈ A}
  change (vertexLaw n η τ ν).real (Prod.fst ⁻¹' E) = _
  rw [vertexLaw_discrete hδ hη ht hn E]
  have h : (fun (x : Fin n → Label ℓ) g (u : Fin n → Fin ℓ) =>
      Set.indicator E (fun _ => (1 : ℝ)) (x,g,u)) =
      (fun _ g _ => Set.indicator A (fun _ => (1 : ℝ)) g) := by
    funext x g u
    by_cases hg : g ∈ A <;> simp [E, Set.indicator, hg]
  rw [h, Path.Expect_joint hδ hη]
  rfl

end GraphClustering.PairTest
end
