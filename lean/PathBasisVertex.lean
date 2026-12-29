module

public import PathBasisProduct
public import PathDegreeTail
public import PathUniformTransfer
public import PathMatrixMeasurable

/-! Graph and vertex observations for the actual finite basis. The data
matrix is built with the auxiliary draws, and the open functional uses
the signed vertex loadings. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section

namespace GraphClustering.Path.Basis

open MeasureTheory Filter Matrix Finset Degree PairTest

variable {ℓ n j D L : ℕ} {δ R τ t₀ : ℝ} {η : Param ℓ}

def conditional (ν : Fin ℓ → Measure ℝ) : Conditional ℓ n (Vertex n ℓ) :=
  fun x g h => (loadingLaw ν x).map (fun b => ((x,g,h),b))

theorem conditional_prob (ν : Fin ℓ → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    (x : Fin n → Label ℓ) (g : Graph n) (h : Fin n → Fin ℓ) :
    IsProbabilityMeasure (conditional ν x g h) := by
  constructor
  rw [conditional, Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ,
    measure_univ]

def comparison (n : ℕ) (η : Param ℓ) (τ : ℝ) (ν : Fin ℓ → Measure ℝ) :
    Measure (Vertex n ℓ) := Path.experiment (swappedMass η τ) (conditional ν)

def dataAt (η : Param ℓ) (v : Vertex n ℓ) : Data n :=
  fromGraph η v.1.2.1 v.1.2.2

def functional (opened : Bool) (v : Vertex n ℓ) : Mat n →ₗ[ℝ] ℝ :=
  if opened then openForm (vertexSignal v.1.1 v.2) else closedForm n

def statistic (opened : Bool) (η : Param ℓ) (L : ℕ) (e : Fin j → Candidate)
    (v : Vertex n ℓ) : ℝ :=
  functional opened v (chain (fun i => Path.raw (dataAt η v) L (e i)))

def element (opened : Bool) (η : Param ℓ) (t₀ : ℝ) (r : Word j D L)
    (v : Vertex n ℓ) : ℝ :=
  functional opened v (term (dataAt η v) t₀ r)

theorem element_measurable (opened : Bool) (η : Param ℓ) (t₀ : ℝ) (r : Word j D L) :
    Measurable (element (n := n) opened η t₀ r) := by
  apply measurable_from_prod_countable_right
  rintro ⟨x,g,h⟩
  let M := term (fromGraph η g h) t₀ r
  cases opened with
  | false =>
    exact measurable_const (a := M.trace / n)
  | true =>
    change Measurable (fun b => form M (vertexSignal x b))
    have hx := continuous_vertexSignal x
    exact (hx.dotProduct (continuous_const.matrix_mulVec hx)).measurable

theorem statistic_expansion (opened : Bool) (η : Param ℓ) (D L : ℕ)
    (e : Fin j → Candidate) (ht : 0 < t₀) (v : Vertex n ℓ) :
    statistic opened η L (fun i => truncate D (e i)) v =
      ∑ r : Word j D L, coeff e t₀ r * element opened η t₀ r v :=
  linear_expansion (dataAt η v) D L e ht (functional opened v)

def excluded (n : ℕ) : Set (Graph n) :=
  {g | ¬Upper g ∨ ∃ i, degreeCutoff n < Degree.degree g i}

theorem untruncated (opened : Bool) (η : Param ℓ) (L : ℕ)
    (e : Fin j → Candidate) (v : Vertex n ℓ) (hv : v.1.2.1 ∉ excluded n) :
    statistic opened η L e v =
      statistic opened η L (fun i => truncate (degreeCutoff n) (e i)) v := by
  have hu : Upper v.1.2.1 := by_contra fun h => hv (Or.inl h)
  have hd (i : Fin n) : Path.degree (dataAt η v) i ≤ degreeCutoff n := by
    rw [dataAt, fromGraph_degree hu]
    exact le_of_not_gt fun h => hv (Or.inr ⟨i,h⟩)
  unfold statistic
  exact congrArg (fun F => functional opened v (chain F))
    (funext fun i => raw_eq_truncate (dataAt η v) L (e i) hd)

theorem excluded_real [NeZero ℓ] (hδ : 0 < δ) (hη : InBox δ R η) (ht : |τ| ≤ 1)
    (hn : 2 * R ^ 2 / δ ≤ n) (ν : Fin ℓ → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)] :
    (vertexLaw n η τ ν).real {v | v.1.2.1 ∈ excluded n} =
      graphAvg (n := n) η τ degreeFailure := by
  rw [vertexLaw_graph hδ hη ht hn, graphAvg, graphAvg]
  refine sum_congr rfl fun x _ => congrArg (fun y => _ * y) ?_
  unfold edgeAvg
  refine sum_congr rfl fun g _ => ?_
  by_cases hw : (∏ e, coin (edgeRate η τ x e) (g e)) = 0
  · simp [hw]
  have hu := graph_support η τ x g hw
  simp [Set.indicator, excluded, hu, degreeFailure]

end GraphClustering.Path.Basis
end
