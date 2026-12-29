module

public import CyclePair
public import Mathlib.Data.Sigma.Basic

/-!
Appendix P, Step 1. If every factor of a trace forms a loop of length
two, adjacency forces its slots to match one entire trace of equal order.
The partner labels and the orders of the partner traces can be arbitrary.
-/

@[expose] public section

namespace GraphClustering.Cycle

variable {k : ℕ} [NeZero k]

variable {ι : Type*} {order : ι → ℕ}

abbrev FamilySlot {ι : Type*} (order : ι → ℕ) := Σ j, Slot (order j)

def familyRow (z : FamilySlot order) : FamilySlot order := ⟨z.1, rowMate z.2⟩

variable [∀ j, NeZero (order j)]

def familyCol (z : FamilySlot order) : FamilySlot order := ⟨z.1, colMate z.2⟩

/-- A slot matching that carries both kinds of edges to edges lands on a
single labelled partner, covers it, and preserves the order of the trace. -/
theorem completePair_partner {f : Slot k → FamilySlot order}
    (hf : Function.Injective f)
    (hr : ∀ x, f (rowMate x) = familyRow (f x))
    (hc : ∀ x, f (colMate x) = familyCol (f x)) :
    ∃ j : ι, k = order j ∧ ∃ σ : Slot k ≃ Slot (order j),
      (∀ x, f x = ⟨j, σ x⟩) ∧
      (∀ x, σ (rowMate x) = rowMate (σ x)) ∧
      (∀ x, σ (colMate x) = colMate (σ x)) := by
  let j := (f (0, false)).1
  have hlabel : ∀ x, (f x).1 = j := by
    apply slot_induction (P := fun x => (f x).1 = j) (x := (0, false)) rfl
    · intro x hx
      rw [hr]
      exact hx
    · intro x hx
      rw [hc]
      exact hx
  have hlift : ∀ x, ∃ y : Slot (order j), f x = ⟨j, y⟩ := by
    intro x
    have hx := hlabel x
    generalize f x = z at hx ⊢
    rcases z with ⟨i, y⟩
    change i = j at hx
    subst i
    exact ⟨y, rfl⟩
  choose g hg using hlift
  have gr (x) : g (rowMate x) = rowMate (g x) := by
    have h := hr x
    rw [hg, hg] at h
    exact sigma_mk_injective (β := fun i => Slot (order i)) (i := j) h
  have gc (x) : g (colMate x) = colMate (g x) := by
    have h := hc x
    rw [hg, hg] at h
    exact sigma_mk_injective (β := fun i => Slot (order i)) (i := j) h
  have ginj : Function.Injective g := by
    intro x y h
    apply hf
    rw [hg, hg, h]
  have gsurj : Function.Surjective g := by
    apply slot_induction (P := fun y => ∃ x, g x = y)
      (x := g (0, false)) ⟨(0, false), rfl⟩
    · rintro _ ⟨x, rfl⟩
      exact ⟨rowMate x, gr x⟩
    · rintro _ ⟨x, rfl⟩
      exact ⟨colMate x, gc x⟩
  let σ := Equiv.ofBijective g ⟨ginj, gsurj⟩
  refine ⟨j, ?_, σ, hg, gr, gc⟩
  have hcard := Fintype.card_congr σ
  simp only [Slot, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at hcard
  exact Nat.mul_right_cancel (by decide : 0 < 2) hcard

end GraphClustering.Cycle
