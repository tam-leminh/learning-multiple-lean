module

public import CycleLoopBase
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.Fin.Basic

/-! Expansion of a trace into products over the successive positions of a cycle. -/

@[expose] public section
open Matrix
namespace GraphClustering.Cycle
noncomputable section

variable {α R : Type*} [Fintype α] [DecidableEq α] [CommSemiring R]

private theorem pow_paths (A : Matrix α α R) (k : ℕ) (x y : α) :
    (A ^ (k + 1)) x y = ∑ w : Fin k → α,
      (∏ i : Fin k, A (Fin.cons (α := fun _ => α) x w i.castSucc) (w i)) *
        A (Fin.cons (α := fun _ => α) x w (Fin.last k)) y := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply,
      ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k+1) => α)),
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ih, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Fin.prod_univ_succ]
    simp only [Fin.consEquiv_apply, Fin.castSucc_zero, Fin.cons_zero, Fin.castSucc_succ,
      Fin.cons_succ, ← Fin.succ_last, mul_assoc]

/-- Trace as a sum over closed walks with labelled starting position. -/
theorem trace_paths (A : Matrix α α R) (k : ℕ) [NeZero k] :
    trace (A ^ k) = ∑ w : Fin k → α, ∏ i : Fin k, A (w i) (w (i+1)) := by
  cases k with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ k =>
    rw [trace, ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k+1) => α)),
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [diag_apply, pow_paths]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hs (i : Fin k) : i.castSucc + 1 = i.succ := by
      ext
      rw [Fin.val_add_one]
      simp [Fin.castSucc_ne_last]
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.consEquiv_apply, hs, Fin.cons_succ, Fin.last_add_one, Fin.cons_zero]

end
end GraphClustering.Cycle
