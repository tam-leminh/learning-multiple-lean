module

public import PathWalkBase

/-! Posterior and loading tables left independent of the finite label
and graph outcome in the comparison experiment. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
namespace GraphClustering.Path.Walk

open MeasureTheory Degree GraphClustering.Path.Basis

abbrev AuxRow (n ℓ : ℕ) := (Fin (n*n+1) → Fin ℓ) × (Fin ℓ → ℝ)
abbrev Aux (n ℓ : ℕ) := Fin n → AuxRow n ℓ

variable {n ℓ : ℕ} {η : Param ℓ} {Q : Fin ℓ → Measure ℝ} {δ R τ : ℝ}

def auxRowLaw (η : Param ℓ) (Q : Fin ℓ → Measure ℝ) : Measure (AuxRow n ℓ) :=
  (Measure.pi (posteriorLaw (n := n) η)).prod (Measure.pi Q)

def auxLaw (η : Param ℓ) (Q : Fin ℓ → Measure ℝ) : Measure (Aux n ℓ) :=
  Measure.pi fun _ => auxRowLaw η Q

def auxAt (a : Fin n → Draw n ℓ) : Aux n ℓ := fun i => (a i).2.2

def lbl (a : Fin n → Draw n ℓ) : Fin n → Label ℓ := fun i => (a i).1

theorem auxAt_measurable : Measurable (auxAt (n := n) (ℓ := ℓ)) := by
  unfold auxAt
  fun_prop

theorem lbl_measurable : Measurable (lbl (n := n) (ℓ := ℓ)) := by
  unfold lbl
  fun_prop

variable [NeZero ℓ] [∀ i, IsProbabilityMeasure (Q i)]

theorem auxRowLaw_prob (hδ : 0 < δ) (hη : InBox δ R η) :
    IsProbabilityMeasure (auxRowLaw (n := n) η Q) := by
  have := posteriorLaw_prob (n := n) hδ hη
  unfold auxRowLaw
  infer_instance

theorem auxLaw_prob (hδ : 0 < δ) (hη : InBox δ R η) :
    IsProbabilityMeasure (auxLaw (n := n) η Q) := by
  have := auxRowLaw_prob (n := n) (Q := Q) hδ hη
  unfold auxLaw
  infer_instance

theorem auxLaw_support (hδ : 0 < δ) (hη : InBox δ R η)
    (hQ : ∀ j, ∀ᵐ b ∂(Q j), b ∈ Set.Icc (0:ℝ) 2) :
    ∀ᵐ u ∂auxLaw (n := n) η Q, ∀ i j, (u i).2 j ∈ Set.Icc (0:ℝ) 2 := by
  have := auxRowLaw_prob (n := n) (Q := Q) hδ hη
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
  have hj : ∀ᵐ b ∂Measure.pi Q, b j ∈ Set.Icc (0:ℝ) 2 :=
    (Measure.tendsto_eval_ae_ae (μ := Q) (i := j)).eventually (hQ j)
  have hi : ∀ᵐ b ∂auxRowLaw (n := n) η Q, b.2 j ∈ Set.Icc (0:ℝ) 2 :=
    Measure.quasiMeasurePreserving_snd.ae hj
  exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n => auxRowLaw (n := n) η Q)
    (i := i)).eventually hi

end GraphClustering.Path.Walk
end
