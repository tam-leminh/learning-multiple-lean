module

public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Prod

/-!
Appendix P, Step 1. A complete pair matches two labelled cycles by a
bijection that preserves both kinds of factors. The image of the initial
position determines the bijection, including its orientation.
-/

@[expose] public section

namespace GraphClustering.Cycle

/-- The two occurrences next to the row factor at each index. -/
abbrev Slot (k : ℕ) := Fin k × Bool

variable {k : ℕ}

/-- The row edge joins (i,false) and (i,true). -/
def rowMate (p : Slot k) : Slot k := (p.1, !p.2)

variable [NeZero k]

/-- The column edge joins (i,true) and (i+1,false), cyclically. -/
def colMate (p : Slot k) : Slot k :=
  if p.2 then (p.1 + 1, false) else (p.1 - 1, true)

/-- Every row and every column edge is paired with an edge of the same kind. -/
abbrev CompletePair (k : ℕ) [NeZero k] :=
  {σ : Equiv.Perm (Slot k) // (∀ p, σ (rowMate p) = rowMate (σ p)) ∧
    (∀ p, σ (colMate p) = colMate (σ p))}

def slotRotation (a : Fin k) : Equiv.Perm (Slot k) where
  toFun p := (a + p.1, p.2)
  invFun p := (p.1 - a, p.2)
  left_inv p := by simp
  right_inv p := by simp

def slotReflection (a : Fin k) : Equiv.Perm (Slot k) where
  toFun p := (a - p.1, !p.2)
  invFun p := (a - p.1, !p.2)
  left_inv p := by simp
  right_inv p := by simp

/-- A starting match with the same bit gives a rotation. A different bit
reverses the order of the indices and swaps the two ends of every row edge. -/
def completePairAt (x : Slot k) : CompletePair k := by
  rcases x with ⟨a, _ | _⟩
  · refine ⟨slotRotation a, fun _ => rfl, ?_⟩
    rintro ⟨i, _ | _⟩ <;> simp [slotRotation, colMate, sub_eq_add_neg, add_assoc]
  · refine ⟨slotReflection a, fun _ => rfl, ?_⟩
    rintro ⟨i, _ | _⟩ <;>
      simp [slotReflection, colMate, sub_eq_add_neg, add_assoc, add_comm]

@[simp] theorem completePairAt_start (x : Slot k) :
    (completePairAt x).1 (0, false) = x := by
  rcases x with ⟨a, _ | _⟩ <;> simp [completePairAt, slotRotation, slotReflection]

open scoped Fin.NatCast in
/-- Starting at any slot, row and column steps reach the whole cycle. -/
theorem slot_induction {P : Slot k → Prop} {x : Slot k} (hx : P x)
    (hr : ∀ y, P y → P (rowMate y)) (hc : ∀ y, P y → P (colMate y)) :
    ∀ y, P y := by
  have hbase : P (x.1, false) := by
    rcases x with ⟨i, _ | _⟩
    · exact hx
    · exact hr _ hx
  have hstep (n : ℕ) : P (x.1 + n, false) := by
    induction n with
    | zero => simpa only [Nat.cast_zero, add_zero] using hbase
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc]
      exact hc _ (hr _ ih)
  have hf (i : Fin k) : P (i, false) := by
    simpa only [Fin.cast_val_eq_self, add_sub_cancel] using hstep (i - x.1).val
  rintro ⟨i, _ | _⟩
  · exact hf i
  · exact hr _ (hf i)

/-- A row step followed by a column step reaches the next index. This forces
the image of every position, even when different positions use the same entry. -/
theorem completePair_ext (σ τ : CompletePair k)
    (h : σ.1 (0, false) = τ.1 (0, false)) : σ = τ := by
  apply Subtype.ext
  apply Equiv.ext
  apply slot_induction (P := fun x => σ.1 x = τ.1 x) h
  · intro x hx
    rw [σ.2.1, τ.2.1, hx]
  · intro x hx
    rw [σ.2.2, τ.2.2, hx]

/-- Evaluation at the initial slot parametrizes all complete pairs. -/
def completePairEquiv (k : ℕ) [NeZero k] : CompletePair k ≃ Slot k where
  toFun σ := σ.1 (0, false)
  invFun := completePairAt
  left_inv σ := completePair_ext _ σ (completePairAt_start _)
  right_inv := completePairAt_start

/-- Exactly 2k choices for a complete pair of labelled traces of order k. -/
theorem card_completePair (k : ℕ) [NeZero k] : Fintype.card (CompletePair k) = 2 * k := by
  rw [Fintype.card_congr (completePairEquiv k)]
  simp [Slot, Nat.mul_comm]

end GraphClustering.Cycle
