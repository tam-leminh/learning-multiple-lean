module

public import CycleGammaCount

/-! The factors from two distinguished pairs are bounded by the two
trace lengths. This gives the cancellation with the inverse eigenvalues
in D* without absolute values on the trace coefficients. -/

@[expose] public section
open Finset GraphClustering.Cycle.Multi
namespace GraphClustering.Cycle.Gamma
noncomputable section

private theorem two_force (a b : ℕ) (ha : 0 < a) :
    b * crossCount ![a-1,b-1] = crossCount ![a,b] := by
  cases a with
  | zero => omega
  | succ a =>
    cases b with
    | zero => simp [crossCount_two]
    | succ b =>
      by_cases h : a = b
      · subst b
        simp [crossCount_two, Nat.factorial_succ]
      · simp [crossCount_two, h]

private theorem four_force (a b c d : ℕ) (ha : 0 < a) :
    b * crossCount ![a-1,b-1,c,d] ≤ crossCount ![a,b,c,d] := by
  cases a with
  | zero => omega
  | succ a =>
    cases b with
    | zero => simp
    | succ b => exact crossCount_four_force a b c d

private theorem four_swap (a b c d : ℕ) :
    crossCount ![a,b,c,d] = crossCount ![c,d,a,b] := by
  suffices h : (crossCount ![a,b,c,d] : ℝ) = crossCount ![c,d,a,b] by exact_mod_cast h
  rw [← integral_heProduct, ← integral_heProduct]
  congr 1
  funext x
  simp [heProduct, Fin.prod_univ_succ]
  ring

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

def markPair (a : Pair σ) (l : σ) : Pair σ := (a.1.mark l, a.2.mark l)

omit [DecidableEq σ] in
theorem linkedCount_symm (a b : Pair σ) : linkedCount a b = linkedCount b a := by
  rw [linkedCount, linkedCount, mul_comm (pairCount a)]
  congr 1
  exact prod_congr rfl fun _ _ => four_swap _ _ _ _

theorem pairCount_mark (a : Pair σ) (l : σ) (hl : 0 < a.1.counts l) :
    a.2.counts l * pairCount (markPair a l) = pairCount a := by
  unfold pairCount
  rw [← mul_prod_erase _ _ (mem_univ l), ← mul_prod_erase univ
    (fun j => crossCount ![a.1.counts j,a.2.counts j]) (mem_univ l), ← mul_assoc]
  congr 1
  · simpa only [markPair, Term.mark, lower, Function.update_self] using
      two_force (a.1.counts l) (a.2.counts l) hl
  · exact prod_congr rfl fun j hj => by
      simp only [markPair, Term.mark, lower, Function.update_of_ne (mem_erase.mp hj).1]

theorem fourCount_mark (a b : Pair σ) (l : σ) (hl : 0 < a.1.counts l) :
    a.2.counts l * fourCount (markPair a l) b ≤ fourCount a b := by
  unfold fourCount
  rw [← mul_prod_erase _ _ (mem_univ l), ← mul_prod_erase univ
    (fun j => crossCount ![a.1.counts j,a.2.counts j,b.1.counts j,b.2.counts j])
    (mem_univ l), ← mul_assoc]
  apply Nat.mul_le_mul
  · simpa only [markPair, Term.mark, lower, Function.update_self] using
      four_force (a.1.counts l) (a.2.counts l) (b.1.counts l) (b.2.counts l) hl
  · exact le_of_eq (prod_congr rfl fun j hj => by
      simp only [markPair, Term.mark, lower, Function.update_of_ne (mem_erase.mp hj).1])

theorem linkedCount_mark (a b : Pair σ) (l : σ) (hl : 0 < a.1.counts l) :
    a.2.counts l * linkedCount (markPair a l) b ≤ linkedCount a b := by
  rw [linkedCount, linkedCount, Nat.mul_sub, ← mul_assoc, pairCount_mark _ _ hl]
  exact Nat.sub_le_sub_right (fourCount_mark a b l hl) _

/-- Number of linked pairings, counted with a distinguished pair on
traces 1 and 2 and a second distinguished pair on traces 3 and 4. -/
def markedCount (a b : Pair σ) : ℕ :=
  ∑ l, ∑ m, a.1.counts l * a.2.counts l * (b.1.counts m * b.2.counts m) *
    linkedCount (markPair a l) (markPair b m)

/-- The diagram factor n₁₂ n₃₄ / (r₁ r₃) is at most one, expressed
without division so the zero-degree cases are covered as well. -/
theorem markedCount_le (a b : Pair σ) :
    markedCount a b ≤ (∑ l, a.1.counts l) * (∑ m, b.1.counts m) * linkedCount a b := by
  rw [markedCount, sum_mul, sum_mul]
  refine sum_le_sum fun l _ => ?_
  rw [mul_sum, sum_mul]
  refine sum_le_sum fun m _ => ?_
  by_cases ha : 0 < a.1.counts l
  · by_cases hb : 0 < b.1.counts m
    · rw [show ∀ v : ℕ, a.1.counts l * a.2.counts l * (b.1.counts m * b.2.counts m) * v =
        a.1.counts l * b.1.counts m * (b.2.counts m * (a.2.counts l * v)) by intro v; ring]
      apply Nat.mul_le_mul_left
      refine le_trans (Nat.mul_le_mul_left _ (linkedCount_mark a (markPair b m) l ha)) ?_
      rw [linkedCount_symm a, linkedCount_symm a b]
      exact linkedCount_mark b a m hb
    · simp [Nat.eq_zero_of_not_pos hb]
  · simp [Nat.eq_zero_of_not_pos ha]

end
end GraphClustering.Cycle.Gamma
