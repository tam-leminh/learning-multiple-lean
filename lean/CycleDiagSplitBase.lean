module

public import CycleDiag

/-! Appendix P. The two matchings of the positions within a trace.
For each matching the chosen orientation agrees with the factor in
`slotWeight`. -/

@[expose] public section
noncomputable section
namespace GraphClustering.Cycle.Diag
open Finset

variable {M : ℕ} {τ : Type*}

theorem mate_fst (k : τ → Order M) (c : Bool) (a : Pts k) :
    (mate k c a).1 = a.1 := rfl

theorem mate_bit (k : τ → Order M) (c : Bool) (a : Pts k) :
    (mate k c a).2.2 = !a.2.2 := by
  rcases a with ⟨i,j,_|_⟩ <;> cases c <;> rfl

theorem mate_ne (k : τ → Order M) (c : Bool) (a : Pts k) : mate k c a ≠ a := by
  intro ha
  have h := mate_bit k c a
  rw [ha] at h
  cases a.2.2 <;> simp_all

theorem mate_inv (k : τ → Order M) (c : Bool) : Function.Involutive (mate k c) := by
  rintro ⟨i,j,_|_⟩ <;> cases c <;> simp [mate, rowMate, colMate]
  · exact sub_add_cancel j 1
  · exact add_sub_cancel_right j 1

variable [Fintype τ]

/-- A row factor starts at `false`, a column factor at `true`. -/
def reps (k : τ → Order M) (c : Bool) : Finset (Pts k) :=
  univ.filter fun a => a.2.2 = c

theorem mem_reps (k : τ → Order M) (c : Bool) (a : Pts k) :
    a ∈ reps k c ↔ a.2.2 = c := by simp [reps]

theorem mem_reps_iff (k : τ → Order M) (c : Bool) (a : Pts k) :
    a ∈ reps k c ↔ mate k c a ∉ reps k c := by
  rw [mem_reps, mem_reps, mate_bit]
  cases a.2.2 <;> cases c <;> decide

theorem prod_reps (k : τ → Order M) (c : Bool) (F : Pts k → ℝ) :
    (∏ a ∈ reps k c, F a) = ∏ i, ∏ j : Fin (k i).val, F ⟨i,j,c⟩ := by
  rw [reps, prod_filter, Fintype.prod_sigma]
  refine prod_congr rfl fun i _ => ?_
  rw [Fintype.prod_prod_type]
  refine prod_congr rfl fun j _ => ?_
  cases c <;> simp

variable [DecidableEq τ]

/-- Number of positions occupied by means in trace `i`. -/
def fixedCount (k : τ → Order M) (f : Pts k → Pts k) (i : τ) : ℕ :=
  (univ.filter fun x : Slot (k i).val => f ⟨i,x⟩ = ⟨i,x⟩).card

end GraphClustering.Cycle.Diag
end
