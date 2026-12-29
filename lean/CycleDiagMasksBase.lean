module

public import CycleDiagLabels
public import CycleDiagClosedBase
public import CycleDiagExpansion

/-! Appendix P. Partition labelled diagrams by the subset of traces
containing a break. Membership in that subset is constant across a
matched pair of positions. -/

@[expose] public section
noncomputable section
namespace GraphClustering.Cycle.Diag
open Finset
open scoped Classical

variable {ι κ I σ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [Fintype I]

theorem labelled_empty (τ : Type*) [Fintype τ] [DecidableEq τ] [IsEmpty τ]
    (M : ℕ) (mix : Bool) (A : I → Coordinate ι κ) (s : I → σ) (b : I → ℝ) :
    labelled τ M mix A s b = 1 := by
  have hv (k : τ → Order M) (f : Pts k → Pts k) : Valid k mix f :=
    ⟨fun a => isEmptyElim a.1, fun a => isEmptyElim a.1, fun i => isEmptyElim i,
      fun _ i => isEmptyElim i⟩
  have hs (l : τ → I) (k : τ → Order M) (f : Pts k → Pts k) :
      Shared (s ∘ l) f := fun a => isEmptyElim a.1
  simp [labelled, total, hv, hs, Residual, term, raw, Pts]

namespace Masks

variable {τ : Type} [DecidableEq τ] {M : ℕ}

def split (S : Finset τ) : ↥S ⊕ {i // i ∉ S} ≃ τ :=
  Equiv.sumCompl (fun i => i ∈ S)

theorem left_iff (S : Finset τ) (i : τ) :
    ((split S).symm i).isLeft = true ↔ i ∈ S := by
  obtain ⟨u,rfl⟩ := (split S).surjective i
  rw [Equiv.symm_apply_apply]
  rcases u with u|u
  · exact iff_of_true rfl u.property
  · exact iff_of_false Bool.false_ne_true u.property

def test (S : Finset τ) (k : τ → Order M) (f : Pts k → Pts k) : Prop :=
  (∀ a, ((split S).symm (f a).1).isLeft = ((split S).symm a.1).isLeft) ∧
    ∀ i, (∃ x c, Break k f c ⟨i,x⟩) ↔ i ∈ S

variable [Fintype τ]

theorem unique_mask {k : τ → Order M} {f : Pts k → Pts k} (hv : Valid k false f) :
    ∃! S : Finset τ, test S k f := by
  let S := univ.filter fun i => ∃ x c, Break k f c ⟨i,x⟩
  have h (i : τ) : i ∈ S ↔ ∃ x c, Break k f c ⟨i,x⟩ := by simp [S]
  refine ⟨S, ⟨?_,fun i => (h i).symm⟩, ?_⟩
  · intro a
    rw [Bool.eq_iff_iff, left_iff, left_iff, h, h]
    exact hv.break_iff a
  · intro T hT
    exact Finset.ext fun i => (hT.2 i).symm.trans (h i).symm

theorem total_masks (M : ℕ) (A : τ → Coordinate ι κ) (s : τ → σ) :
    total M false A s (fun _ _ => True) =
      ∑ S ∈ (univ : Finset τ).powerset, total M false A s (test S) := by
  unfold total
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun f _ => ?_
  by_cases h : Valid k false f ∧ Shared s f ∧ True
  · obtain ⟨S,hS,huniq⟩ := unique_mask h.1
    rw [sum_eq_single S]
    · rw [ite_eq_left h, ite_eq_left ⟨h.1,h.2.1,hS⟩]
    · intro T _ hT
      exact ite_eq_right fun h' => hT (huniq T h'.2.2)
    · simp
  · rw [ite_eq_right h]
    symm
    exact sum_eq_zero fun _ _ =>
      ite_eq_right fun h' => h ⟨h'.1,h'.2.1,trivial⟩

end Masks

variable [Fintype σ] [DecidableEq σ]

/-- Every trace in a mixed diagram has a mean and a noise position.
Consequently every trace already has a break. -/
theorem wickSum_mixed (h M : ℕ) (A : I → Coordinate ι κ) (s : I → σ) (b : I → ℝ) :
    Multi.wickSum h M A s b true = labelled (Fin h) M true A s b := by
  rw [wickSum_total, labelled]
  refine sum_congr rfl fun l _ => congrArg (_ * ·) ?_
  unfold total
  refine sum_congr rfl fun k _ => sum_congr rfl fun f _ => ?_
  by_cases hv : Valid k true f
  · simp only [hv.mixed_residual, and_true]
  · simp only [hv, false_and, ite_false]

theorem wickSum_masks (h M : ℕ) (A : I → Coordinate ι κ) (s : I → σ) (b : I → ℝ) :
    Multi.wickSum h M A s b false =
      ∑ S ∈ (univ : Finset (Fin h)).powerset, ∑ labels : Fin h → I, (∏ i, b (labels i)) *
        total M false (A ∘ labels) (s ∘ labels) (Masks.test S) := by
  rw [wickSum_total]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [Masks.total_masks, mul_sum]

end GraphClustering.Cycle.Diag
end
