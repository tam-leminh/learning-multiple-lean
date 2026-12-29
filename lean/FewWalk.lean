module

public import FewProfile

/-! The entire family of path inequalities is a closed condition on the signal, strength and normalized profile. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Replicate GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.Cube GraphClustering.PairTest GraphClustering.Interval GraphClustering.Path
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Few

variable {ℓ : ℕ} {i j : Fin ℓ} {g : Given} {P : Population ℓ} {U : Set (Coords ℓ)}
variable {z : Point i j g} {r K a u δ T δ₀ B₀ B₁ B₂ l D c η b : ℝ} {m n p : ℕ}
variable {h : Region P a u U z r K}


theorem strong_closed {Θ E : Type} [MeasurableSpace Θ] [TopologicalSpace E]
    [TopologicalSpace.PseudoMetrizableSpace E] {f : Θ → E} {S : Set E}
    (hf : StronglyMeasurable f) (hs : IsClosed S) : MeasurableSet (f ⁻¹' S) := by
  let _ : MeasurableSpace E := borel E
  let _ : BorelSpace E := ⟨rfl⟩
  exact hs.measurableSet.preimage hf.measurable

open Matrix in
theorem length_continuous (W : Mat n) :
    Continuous fun x : Path.Vec n => length (W *ᵥ x) := by
  have h : Continuous fun x : Path.Vec n => W *ᵥ x := continuous_const.matrix_mulVec continuous_id
  exact (h.dotProduct h).sqrt

open Matrix in
theorem joint_walk {Θ ι : Type} [MeasurableSpace Θ]
    (H : ι → Mat n) (R : ι → Space) {X : Θ → Path.Vec n} {S : Θ → Space} {ν : Θ → ℝ}
    (hX : Measurable X) (hS : StronglyMeasurable fun x => Path.profile (S x))
    (hv : Measurable ν) (lam M d r : ℝ) :
    MeasurableSet {x | MixedBounds H (X x) (S x) R (ν x) lam M d r} := by
  let F := fun x => (X x,ν x,Path.profile (S x))
  let A := (∀ i, |Z (H i) - ‖R i‖ ^ 2| ≤ r) ∧
    (∀ i, 0 < Z (H i)) ∧ (∀ i, (normalized (H i)).IsSymm) ∧
    (∀ i, ((normalized (H i)) ^ 2).trace = (n : ℝ)) ∧
    (∀ i j, |innerTrace (normalized (H i)) (normalized (H j)) -
      ⟪Path.profile (R i),Path.profile (R j)⟫| ≤ traceFactor d * r)
  let B := {w : Path.Vec n × ℝ × Space | ∀ i, |w.2.1 * form (normalized (H i)) w.1 -
    √lam * ⟪w.2.2,Path.profile (R i)⟫| ≤ signalFactor M d * r}
  let C := {x : Path.Vec n | ∀ i, length (normalized (H i) *ᵥ x) +
    length ((normalized (H i)) ^ 2 *ᵥ x) + ((normalized (H i)) ^ 4).trace / n ≤ momentCap M d}
  have eq : {x | MixedBounds H (X x) (S x) R (ν x) lam M d r} =
      {x : Θ | A} ∩ (F ⁻¹' B ∩ X ⁻¹' C) := by
    ext x
    constructor
    · exact fun hh => ⟨⟨hh.z,hh.positive,hh.symm,hh.trace,hh.mixed⟩,hh.openForm,hh.moments⟩
    · rintro ⟨⟨h1,h2,h3,h4,h5⟩,h6,h7⟩
      exact ⟨h1,h2,h3,h4,h6,h5,h7⟩
  rw [eq]
  have hf : StronglyMeasurable F := hX.stronglyMeasurable.prodMk (hv.stronglyMeasurable.prodMk hS)
  refine MeasurableSet.inter ?_ ((strong_closed hf ?_).inter (strong_closed hX.stronglyMeasurable ?_))
  · by_cases ha : A <;> simp [ha]
  · unfold B
    rw [Set.ofPred_forall]
    refine isClosed_iInter fun i => isClosed_le ?_ continuous_const
    have hc : Continuous fun x : Path.Vec n => form (normalized (H i)) x :=
      continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
    exact ((continuous_snd.fst.mul (hc.comp continuous_fst)).sub
      (continuous_const.mul (continuous_snd.snd.inner continuous_const))).abs
  · unfold C
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le
      (((length_continuous _).add (length_continuous _)).add continuous_const) continuous_const

theorem mwalk [NeZero ℓ] (h : Region P a u U z r K)
    (hl : 0 < l) (hr : ∀ x, Reference.Range (h.pop l x) δ T)
    (B₁ B₂ D c : ℝ) (n : ℕ) :
    MeasurableSet {w : Point i j g × Vertex n ℓ |
      w.2 ∈ matrixEvent (h.pop l w.1) n B₁ B₂ D c} := by
  rw [measurableSet_setOfPred]
  refine mcount (fun x v => v ∈ matrixEvent (h.pop l x) n B₁ B₂ D c) ?_
  rintro ⟨x,G,a'⟩
  apply measurableSet_setOfPred.mp
  let I := {v // Basis.Eligible P.η P.η B₁ 4 (1/2) v}
  let e : I → Candidate := fun v => v.val
  have hX : Measurable fun v : Point i j g × Path.Vec n => vertexSignal x v.2 :=
    (continuous_vertexSignal x).measurable.comp measurable_snd
  have hS : StronglyMeasurable fun v : Point i j g × Path.Vec n =>
      Path.profile (profileVector (h.pop l v.1)) := (mprofile h hr).comp_measurable measurable_fst
  have hv : Measurable fun v : Point i j g × Path.Vec n => (h.pop l v.1).ν :=
    (mstrength h l).comp measurable_fst
  have he (v : Point i j g) : (h.pop l v).ν^2 * (h.pop l v).Phi = l := h.signal hl v
  simp only [matrixEvent,Likelihood.mixed,Basis.walkSuccess,Set.mem_ofPred_eq,mixedEvent,he,h.eta]
  exact joint_walk (graphMatrices P.η G a' (Basis.walkCutoff n B₂) e)
    (fun v => vector P.η (e v)) hX hS hv l D (min (1/2) (4/2)) (c * Path.scale n)

end GraphClustering.Few
end
