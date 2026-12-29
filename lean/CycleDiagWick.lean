module

public import CycleDiagWickStep

/-! Appendix P, Step 1. The Wick multiplicity is exactly the number of
involutions of all slots satisfying the colour and trace restrictions.
Inactive slots are fixed, including when the noise set is empty. -/

@[expose] public section
open Finset
open scoped Classical
namespace GraphClustering.Cycle.Diag
noncomputable section

variable {α τ β : Type*} [Fintype α] [Fintype τ] [Fintype β]
  [DecidableEq α] [DecidableEq τ] [DecidableEq β]

omit [Fintype τ] [Fintype β] [DecidableEq τ] [DecidableEq β] in
theorem wickPairs_empty (t : α → τ) (w : α → β) : wickPairs t w ∅ = {id} := by
  ext f
  rw [mem_wickPairs, mem_singleton]
  constructor
  · intro h
    exact funext fun x => h.fixes (notMem_empty _)
  · rintro rfl
    simp [WickPair, Function.Involutive]

theorem colourProduct_card (t : α → τ) (w : α → β) (D : Finset α) :
    (∏ b, colourFactor t w D b) = (wickPairs t w D).card := by
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    rcases D.eq_empty_or_nonempty with h | ⟨x,hx⟩
    · subst D
      rw [wickPairs_empty, card_singleton]
      refine prod_eq_one fun b _ => ?_
      rw [colourFactor, Multi.crossCount]
      simp [Multi.degree]
    rw [colourProduct_step t w hx, wickPairs_step t w hx]
    refine sum_congr rfl fun y _ => ih _ ?_
    exact ⟨(erase_subset _ _).trans (erase_subset _ _),
      fun h => (notMem_erase x D) (mem_of_mem_erase (h hx))⟩

/-- Each pair connects distinct traces and carries one shared colour.
No ordering or nonemptiness assumptions on the sets of labels are needed. -/
theorem crossCount_card (t : α → τ) (w : α → β) (D : Finset α) :
    (∏ b, Multi.crossCount (fun i => (D.filter (fun a => t a = i ∧ w a = b)).card)) =
      (univ.filter (fun f : α → α => Function.Involutive f ∧
        (∀ a, f a ≠ a ↔ a ∈ D) ∧ (∀ a ∈ D, t (f a) ≠ t a) ∧ ∀ a, w (f a) = w a)).card := by
  have he (b : β) : (fun i => (D.filter (fun a => t a = i ∧ w a = b)).card) =
      Multi.degree t (D.filter (fun a => w a = b)) := by
    ext i
    simp only [Multi.degree, filter_filter, and_comm]
  simp only [he]
  apply (colourProduct_card t w D).trans
  refine congrArg Finset.card ?_
  ext f
  simp only [mem_wickPairs, WickPair, mem_filter, mem_univ, true_and]

end
end GraphClustering.Cycle.Diag
