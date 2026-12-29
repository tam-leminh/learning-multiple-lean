module

public import PathSampler
public import PathDelete
public import PathBasisRaw
public import PathBasisAvoid

/-! Deletion in the comparison sampler. Erase the selected block and all
incoming bits. Off the erased vertex the same posterior table is read at
the new degree, and the same loading table at the new type. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
namespace GraphClustering.Path.Basis
open MeasureTheory Filter Degree PairTest

variable {ℓ n : ℕ} [NeZero ℓ] {δ R τ M : ℝ} {η : Param ℓ} {ν : Fin ℓ → Measure ℝ}

def dropBlock (i : Fin n) (a : Fin n → Draw n ℓ) (j : Fin n) : Draw n ℓ :=
  if j = i then ((0,false), fun _ => false, fun _ => 0, fun _ => 0)
  else ((a j).1, (fun k => if k.1 = i then false else (a j).2.1 k), (a j).2.2)

theorem dropBlock_measurable (i : Fin n) : Measurable (dropBlock (ℓ := ℓ) i) := by
  apply Measurable.of_eval
  intro j
  by_cases he : j = i
  · simp only [dropBlock, ite_eq_left he]
    exact measurable_const
  · simp only [dropBlock, ite_eq_right he]
    refine Measurable.prodMk (by fun_prop) (Measurable.prodMk (Measurable.of_eval ?_)
      (by fun_prop))
    intro k
    by_cases hk : k.1 = i
    · simp only [ite_eq_left hk]
      exact measurable_const
    · simp only [ite_eq_right hk]
      fun_prop

theorem dropBlock_away (i : Fin n) {a b : Fin n → Draw n ℓ} (hab : ∀ j, j ≠ i → a j = b j) :
    dropBlock i a = dropBlock i b := by
  funext j
  by_cases h : j = i
  · simp [dropBlock,h]
  · simp [dropBlock,h,hab j h]

theorem drawGraph_dropBlock (i : Fin n) (a : Fin n → Draw n ℓ) :
    drawGraph (dropBlock i a) = deleteVertex (drawGraph a) i := by
  funext ⟨j,k⟩
  by_cases hj : j = i
  · simp [drawGraph, tableGraph, deleteVertex, dropBlock,hj]
  by_cases hk : k = i <;> simp [drawGraph, tableGraph, deleteVertex, dropBlock,hj,hk]

theorem drawType_dropBlock {i j : Fin n} (hj : j ≠ i) (a : Fin n → Draw n ℓ) :
    drawType (dropBlock i a) j =
      (a j).2.2.1 (degIdx (deleteVertex (drawGraph a) i) j) := by
  rw [drawType,drawGraph_dropBlock]
  simp [dropBlock,hj]

theorem sampler_dropBlock_unchanged {i j : Fin n} (hj : j ≠ i) (a : Fin n → Draw n ℓ)
    (hg : Upper (drawGraph a)) (ha : adjacent (drawGraph a) i j = false) :
    (sampler (dropBlock i a)).1.1 j = (sampler a).1.1 j ∧
    (sampler (dropBlock i a)).1.2.2 j = (sampler a).1.2.2 j ∧
    (sampler (dropBlock i a)).2 j = (sampler a).2 j := by
  have he : degIdx (drawGraph a) j = degIdx (deleteVertex (drawGraph a) i) j := by
    apply Fin.ext
    simpa [degIdx,ha] using deleted_degree hg hj
  simp only [sampler, drawGraph_dropBlock, ← he, drawType]
  simp [dropBlock,hj]

variable {j D L b : ℕ} {opened : Bool} {t₀ A : ℝ}

/-- The erased block is unavailable in the reduced experiment. Its
vertex must also be excluded from the paths of the centered matrix. -/
def erasedElement (opened : Bool) (η : Param ℓ) (t₀ : ℝ) (r : Word j D L)
    (i : Fin n) (a : Fin n → Draw n ℓ) : ℝ :=
  partElement opened η t₀ r i (fun _ => true) (sampler (dropBlock i a))

theorem erasedElement_measurable (opened : Bool) (η : Param ℓ) (t₀ : ℝ) (r : Word j D L)
    (i : Fin n) : Measurable (erasedElement opened η t₀ r i) :=
  ((partElement_measurable _ _ _ _ _ _).comp sampler_measurable).comp (dropBlock_measurable i)

/-- Numerical input for a single word and vertex. -/
def lossPower (opened : Bool) (η : Param ℓ) (t₀ : ℝ) (r : Word j D L)
    (b : ℕ) (i : Fin n) (a : Fin n → Draw n ℓ) : ℝ :=
  |element opened η t₀ r (sampler a) - erasedElement opened η t₀ r i a| ^ (2*b)

theorem lossPower_measurable (opened : Bool) (η : Param ℓ) (t₀ : ℝ) (r : Word j D L)
    (b : ℕ) (i : Fin n) : Measurable (lossPower opened η t₀ r b i) := by
  have hm := (element_measurable (n := n) opened η t₀ r).comp sampler_measurable
  exact (continuous_abs.measurable.comp (hm.sub (erasedElement_measurable _ _ _ r i))).pow_const _

def LossBounds (n : ℕ) (η : Param ℓ) (τ : ℝ) (ν : Fin ℓ → Measure ℝ)
    (opened : Bool) (j D L : ℕ) (t₀ : ℝ) (b : ℕ) (A : ℝ) : Prop :=
  ∀ (r : Word j D L) (i : Fin n),
    Integrable (lossPower opened η t₀ r b i) (Measure.pi (drawLaw η τ ν)) ∧
    (∫ a, lossPower opened η t₀ r b i a ∂Measure.pi (drawLaw η τ ν)) ≤ (A / n) ^ (2*b)

theorem LossBounds.deletion (h : LossBounds n η τ ν opened j D L t₀ b A) :
    BasisDeletion (drawLaw (n := n) η τ ν)
      (fun r : Word j D L => element opened η t₀ r ∘ sampler) b A := by
  refine ⟨fun r => (element_measurable _ _ _ r).comp sampler_measurable, ?_⟩
  intro r
  refine ⟨erasedElement opened η t₀ r,
    erasedElement_measurable _ _ _ r,
    ?_, fun i => (h r i).1, fun i => (h r i).2⟩
  intro i a c hac
  simp only [erasedElement, dropBlock_away i hac]

/-- With the sampler fixed, only the individual deletion moments and
the deterministic estimates on the five means are required. -/
theorem uniform_raw_sampler {ι : Type*} (hδ : 0 < δ) (hR : δ ≤ R) (hM : 0 < M) :
    ∃ b : ℕ, 0 < b ∧ ∀ A B K : ℝ, 0 ≤ A → 0 ≤ K →
      ∀ᶠ n : ℕ in atTop, ∀ (η : Param ℓ) (τ : ℝ), InBox δ R η → |τ| ≤ 1 →
      ∀ (ν : Fin ℓ → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
        (L : ℕ) (t₀ : ℝ), (L:ℝ)+1 ≤ K * (1+Real.log n) → 0 < t₀ →
      (∀ z ∈ orders, LossBounds n η τ ν z.1 z.2 (degreeCutoff n) L t₀ b A) →
      ∀ (s : Candidate) (e : ι → Candidate) (C c : ℝ), 0 ≤ C →
      (∀ i, Bounded t₀ B (e i)) → MeanBounds n η τ ν L s e C c →
      (vertexLaw n η τ ν).real {v | ¬rawEvent η L s e (C+1) (1+c) v} ≤ 95 * (n:ℝ)^(-M) := by
  obtain ⟨b,hb,hu⟩ := uniform_raw (ℓ := ℓ) (ι := ι) hδ hR hM
  refine ⟨b,hb,?_⟩
  intro A B K hA hK
  filter_upwards [hu A B K hA hK,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (2*R^2/δ))]
    with n h hn
  intro η τ hη ht ν _ L t₀ hL ht₀ hdel
  have := drawLaw_prob (ν := ν) hδ hη ht hn
  exact h η τ hη ht ν L t₀ hL ht₀ (fun _ => Draw n ℓ) (drawLaw η τ ν) sampler
    (sampler_preserving hδ hη ht hn) (fun z hz => (hdel z hz).deletion)

/-- On every avoiding path, deletion changes the degree arguments
but leaves all centered weights along the path fixed. -/
theorem partFactor_dropBlock (η : Param ℓ) (t₀ : ℝ) (i : Fin n) (r : Index D L)
    (a : Fin n → Draw n ℓ) :
    partFactor (dataAt η (sampler (dropBlock i a))) t₀ i r true =
    partFactorAt (centered (dataAt η (sampler a)))
      (Path.degree (dataAt η (sampler (dropBlock i a)))) t₀ i r true := by
  apply avoiding_weights
  intro v w hv hw
  simp [dataAt, sampler, drawGraph_dropBlock, centered, fromGraph,
    deleteVertex, dropBlock, hv, hw]

end GraphClustering.Path.Basis
end
