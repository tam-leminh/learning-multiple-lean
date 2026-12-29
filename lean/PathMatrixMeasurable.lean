module

public import PathMatrixResult
public import Mathlib.Topology.Instances.Matrix

/-! Appendix N, (38) and (46). Once the discrete observations are fixed,
each simultaneous event is closed in the loadings. No countability of the
candidate family or regularity of the graph-dependent fit is required. -/

@[expose] public section
open Matrix MeasureTheory
open scoped RealInnerProductSpace
namespace GraphClustering.Path
open Degree
noncomputable section

variable {ℓ n : ℕ} {ι : Type*}

theorem continuous_vertexSignal (x : Fin n → Label ℓ) : Continuous (vertexSignal x) := by
  unfold vertexSignal signal
  fun_prop

private theorem continuous_form {X : Vec n → Vec n} (hX : Continuous X) (K : Mat n) :
    Continuous (fun b => form K (X b)) :=
  hX.dotProduct (continuous_const.matrix_mulVec hX)

private theorem continuous_length {X : Vec n → Vec n} (hX : Continuous X) (K : Mat n) :
    Continuous (fun b => length (K *ᵥ X b)) := by
  have h : Continuous (fun b => K *ᵥ X b) := continuous_const.matrix_mulVec hX
  exact (h.dotProduct h).sqrt

private theorem closed_const (p : Prop) : IsClosed {_b : Vec n | p} := by
  by_cases h : p <;> simp [h]

private theorem closed_all {f : ι → Vec n → Prop} (h : ∀ i, IsClosed {b | f i b}) :
    IsClosed {b | ∀ i, f i b} := by
  rw [Set.ofPred_forall]
  exact isClosed_iInter h

private theorem closed_and {p q : Vec n → Prop} (hp : IsClosed {b | p b})
    (hq : IsClosed {b | q b}) : IsClosed {b | p b ∧ q b} := hp.inter hq

theorem rawBounds_closed (K : ι → Mat n) {X : Vec n → Vec n} (hX : Continuous X)
    (S : Space) (R : ι → Space) (M r : ℝ) :
    IsClosed {b | RawBounds K (X b) S R M r} := by
  have he (b : Vec n) : RawBounds K (X b) S R M r ↔
      ((∀ i, (K i).IsSymm) ∧
       (∀ i j, |innerTrace (K i) (K j) - ⟪R i, R j⟫| ≤ r) ∧
       (∀ i, ((K i) ^ 4).trace / n ≤ M)) ∧
      (∀ i, |form (K i) (X b) - ⟪S, R i⟫| ≤ r) ∧
      (∀ i, form (K i ^ 2) (X b) ≤ M ^ 2) ∧
      (∀ i, form (K i ^ 4) (X b) ≤ M ^ 2) := by
    constructor
    · exact fun h => ⟨⟨h.symm, h.mixed, h.trace4⟩, h.openForm, h.second, h.fourth⟩
    · rintro ⟨⟨a,b,c⟩,d,e,f⟩
      exact ⟨a,d,b,e,f,c⟩
  simp only [he]
  refine closed_and (closed_const _) (closed_and (closed_all fun i => ?_)
    (closed_and (closed_all fun i => ?_) (closed_all fun i => ?_)))
  · exact isClosed_le ((continuous_form hX _).sub continuous_const).abs continuous_const
  · exact isClosed_le (continuous_form hX _) continuous_const
  · exact isClosed_le (continuous_form hX _) continuous_const

theorem mixedBounds_closed (K : ι → Mat n) {X : Vec n → Vec n} (hX : Continuous X)
    (S : Space) (R : ι → Space) (ν lam M d r : ℝ) :
    IsClosed {b | MixedBounds K (X b) S R ν lam M d r} := by
  have he (b : Vec n) : MixedBounds K (X b) S R ν lam M d r ↔
      ((∀ i, |Z (K i) - ‖R i‖ ^ 2| ≤ r) ∧
       (∀ i, 0 < Z (K i)) ∧
       (∀ i, (normalized (K i)).IsSymm) ∧
       (∀ i, ((normalized (K i)) ^ 2).trace = (n : ℝ)) ∧
       (∀ i j, |innerTrace (normalized (K i)) (normalized (K j)) -
          ⟪profile (R i), profile (R j)⟫| ≤ traceFactor d * r)) ∧
      (∀ i, |ν * form (normalized (K i)) (X b) -
          Real.sqrt lam * ⟪profile S, profile (R i)⟫| ≤ signalFactor M d * r) ∧
      (∀ i, length (normalized (K i) *ᵥ X b) + length ((normalized (K i)) ^ 2 *ᵥ X b) +
          ((normalized (K i)) ^ 4).trace / n ≤ momentCap M d) := by
    constructor
    · exact fun h => ⟨⟨h.z, h.positive, h.symm, h.trace, h.mixed⟩, h.openForm, h.moments⟩
    · rintro ⟨⟨a,b,c,d,e⟩,f,g⟩
      exact ⟨a,b,c,d,f,e,g⟩
  simp only [he]
  refine closed_and (closed_const _) (closed_and (closed_all fun i => ?_) (closed_all fun i => ?_))
  · exact isClosed_le ((continuous_const.mul (continuous_form hX _)).sub
      continuous_const).abs continuous_const
  · exact isClosed_le (((continuous_length hX _).add (continuous_length hX _)).add
      continuous_const) continuous_const

/-- A closed fiber for each choice of finite variables suffices. -/
theorem measurable_loading_fibers (P : PairTest.Vertex n ℓ → Prop)
    (hP : ∀ x g h, IsClosed {b | P ((x,g,h),b)}) : MeasurableSet {y | P y} := by
  let A := (Fin n → Label ℓ) × Graph n × (Fin n → Fin ℓ)
  have he : {y | P y} = ⋃ a : A, {a} ×ˢ {b | P (a,b)} := by
    ext ⟨a,b⟩
    simp
  rw [he]
  apply MeasurableSet.iUnion
  rintro ⟨x,g,h⟩
  exact (measurableSet_singleton _).prod (hP x g h).measurableSet

/-- The fit and every member of the family may depend on the graph. -/
theorem rawEvent_measurable_fit (θ : Graph n → Param ℓ) (L : Graph n → ℕ)
    (s : Graph n → Candidate) (e : Graph n → ι → Candidate) (M c : ℝ) :
    MeasurableSet {y : PairTest.Vertex n ℓ |
      let g := y.1.2.1
      rawEvent (θ g) (L g) (s g) (e g) M c y} := by
  apply measurable_loading_fibers
  intro x g h
  exact rawBounds_closed (graphMatrices (θ g) g h (L g) (e g)) (continuous_vertexSignal x)
    (vector (θ g) (s g)) (fun i => vector (θ g) (e g i)) M (c * scale n)

theorem mixedEvent_measurable_fit (η : Param ℓ) (θ : Graph n → Param ℓ) (L : Graph n → ℕ)
    (s : Graph n → Candidate) (e : Graph n → ι → Candidate) (ν lam M d c : ℝ) :
    MeasurableSet {y : PairTest.Vertex n ℓ |
      let g := y.1.2.1
      mixedEvent η (θ g) (L g) (s g) (e g) ν lam M d c y} := by
  apply measurable_loading_fibers
  intro x g h
  exact mixedBounds_closed (graphMatrices (θ g) g h (L g) (e g)) (continuous_vertexSignal x)
    (vector η (s g)) (fun i => vector (θ g) (e g i)) ν lam M d (c * scale n)

theorem rawEvent_measurable (θ : Param ℓ) (L : ℕ) (s : Candidate) (e : ι → Candidate)
    (M c : ℝ) :
    MeasurableSet {y : PairTest.Vertex n ℓ | rawEvent θ L s e M c y} :=
  rawEvent_measurable_fit (fun _ => θ) (fun _ => L) (fun _ => s) (fun _ => e) M c

theorem mixedEvent_measurable (η θ : Param ℓ) (L : ℕ) (s : Candidate) (e : ι → Candidate)
    (ν lam M d c : ℝ) :
    MeasurableSet {y : PairTest.Vertex n ℓ | mixedEvent η θ L s e ν lam M d c y} :=
  mixedEvent_measurable_fit η (fun _ => θ) (fun _ => L) (fun _ => s) (fun _ => e) ν lam M d c

/-- The raw input in fitted_paths is the genuine event probability
for the fixed vertex law, including the independent conditional loadings. -/
theorem raw_failure_real [NeZero ℓ] {δ R τ : ℝ} {θ : Param ℓ}
    (hδ : 0 < δ) (hθ : InBox δ R θ) (ht : |τ| ≤ 1) (hn : 2 * R ^ 2 / δ ≤ n)
    (Q : Fin ℓ → Measure ℝ) [∀ i, IsProbabilityMeasure (Q i)]
    (L : ℕ) (s : Candidate) (e : ι → Candidate) (M c : ℝ) :
    (PairTest.vertexLaw n θ τ Q).real {y | ¬rawEvent θ L s e M c y} =
      Expect (jointMass θ τ) (failure (n := n) Q (rawEvent θ L s e M c)) :=
  PairTest.vertexLaw_real hδ hθ ht hn (rawEvent_measurable θ L s e M c).compl

end
end GraphClustering.Path

