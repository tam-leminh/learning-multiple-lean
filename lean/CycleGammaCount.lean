module

public import CycleGammaTrace

/-! Separate the signed weights from the nonnegative count of pairings
that join the two marked trace pairs in (66). -/

@[expose] public section
open Finset MeasureTheory ProbabilityTheory GraphClustering.Cycle.Multi
namespace GraphClustering.Cycle.Gamma
noncomputable section

/-- Any nonempty trace can be chosen as the first endpoint of a pair. -/
theorem crossCount_step {J : Type*} [Fintype J] [DecidableEq J]
    (d : J → ℕ) (i : J) (hi : 0 < d i) :
    crossCount d = ∑ j ∈ univ.erase i, d j * crossCount (lower (lower d i) j) := by
  have h := integral_heProduct_step d i hi
  simp only [integral_heProduct] at h
  exact_mod_cast h

theorem crossCount_two (a b : ℕ) :
    crossCount ![a,b] = if a = b then a.factorial else 0 := by
  have h := integral_heProduct ![a,b]
  simp [heProduct, Fin.prod_univ_succ] at h
  have he : (crossCount ![a,b] : ℝ) = if a = b then (a.factorial : ℝ) else 0 :=
    h.symm.trans (integral_He_mul_He a b)
  split_ifs at he ⊢ <;> exact_mod_cast he

theorem crossCount_four_left_zero (c d : ℕ) :
    crossCount ![0,0,c,d] = crossCount ![c,d] := by
  suffices h : (crossCount ![0,0,c,d] : ℝ) = crossCount ![c,d] by exact_mod_cast h
  rw [← integral_heProduct, ← integral_heProduct]
  simp [heProduct, Fin.prod_univ_succ, He]

theorem crossCount_four_right_zero (a b : ℕ) :
    crossCount ![a,b,0,0] = crossCount ![a,b] := by
  suffices h : (crossCount ![a,b,0,0] : ℝ) = crossCount ![a,b] by exact_mod_cast h
  rw [← integral_heProduct, ← integral_heProduct]
  simp [heProduct, Fin.prod_univ_succ, He]

/-- Force the partner of a selected slot of trace 1 to lie on trace 2. -/
theorem crossCount_four_force (a b c d : ℕ) :
    (b + 1) * crossCount ![a,b,c,d] ≤ crossCount ![a+1,b+1,c,d] := by
  let w : Fin 4 → ℕ := ![a+1,b+1,c,d]
  have he : lower (lower w 0) 1 = ![a,b,c,d] := by
    funext i
    fin_cases i <;> simp [lower, w]
  rw [crossCount_step w 0 (show 0 < a + 1 by omega)]
  have h := single_le_sum (f := fun j => w j * crossCount (lower (lower w 0) j))
    (fun j _ => Nat.zero_le _) (show (1 : Fin 4) ∈ univ.erase 0 by decide)
  rw [he] at h
  exact h

theorem crossCount_disconnected_le (a b c d : ℕ) :
    crossCount ![a,b] * crossCount ![c,d] ≤ crossCount ![a,b,c,d] := by
  by_cases h : a = b
  · subst b
    induction a with
    | zero => rw [crossCount_four_left_zero, crossCount_two]; simp
    | succ a ih =>
      refine le_trans ?_ (crossCount_four_force a a c d)
      rw [crossCount_two, ite_eq_left rfl, Nat.factorial_succ, mul_assoc]
      rw [crossCount_two a a, ite_eq_left rfl] at ih
      exact Nat.mul_le_mul_left _ ih
  · rw [crossCount_two, ite_eq_right h, zero_mul]
    exact Nat.zero_le _

variable {σ : Type*} [Fintype σ]

def pairCount (a : Pair σ) : ℕ :=
  ∏ l, crossCount ![a.1.counts l, a.2.counts l]

def fourCount (a b : Pair σ) : ℕ :=
  ∏ l, crossCount ![a.1.counts l, a.2.counts l, b.1.counts l, b.2.counts l]

def linkedCount (a b : Pair σ) : ℕ :=
  fourCount a b - pairCount a * pairCount b

theorem disconnected_le (a b : Pair σ) :
    pairCount a * pairCount b ≤ fourCount a b := by
  unfold pairCount fourCount
  rw [← prod_mul_distrib]
  exact prod_le_prod fun _ _ => crossCount_disconnected_le _ _ _ _

theorem linkedCount_add (a b : Pair σ) :
    linkedCount a b + pairCount a * pairCount b = fourCount a b :=
  Nat.sub_add_cancel (disconnected_le a b)

theorem linkedCount_shared {a b : Pair σ} (h : 0 < linkedCount a b) :
    ∃ l, 0 < a.1.counts l + a.2.counts l ∧ 0 < b.1.counts l + b.2.counts l := by
  by_contra! hn
  have he : pairCount a * pairCount b = fourCount a b := by
    unfold pairCount fourCount
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun l _ => ?_
    by_cases ha : 0 < a.1.counts l + a.2.counts l
    · have hb := hn l ha
      rw [show b.1.counts l = 0 by omega, show b.2.counts l = 0 by omega,
        crossCount_four_right_zero, crossCount_two 0 0]
      simp
    · rw [show a.1.counts l = 0 by omega, show a.2.counts l = 0 by omega,
        crossCount_four_left_zero, crossCount_two 0 0]
      simp
  simp [linkedCount, he] at h

theorem contract_pair (a : Pair σ) :
    contract ![a.1,a.2] = a.1.scalar * a.2.scalar * pairCount a := by
  unfold contract pairCount
  rw [Nat.cast_prod]
  congr 1
  · simp [Fin.prod_univ_succ]
  · refine prod_congr rfl fun l _ => ?_
    have he : (fun j => (![a.1,a.2] j).counts l) = ![a.1.counts l,a.2.counts l] := by
      funext j
      fin_cases j <;> rfl
    rw [he]

theorem contract_four (a b : Pair σ) :
    contract ![a.1,a.2,b.1,b.2] =
      a.1.scalar * a.2.scalar * (b.1.scalar * b.2.scalar) * fourCount a b := by
  unfold contract fourCount
  rw [Nat.cast_prod]
  congr 1
  · simp [Fin.prod_univ_succ, mul_assoc]
  · refine prod_congr rfl fun l _ => ?_
    have he : (fun j => (![a.1,a.2,b.1,b.2] j).counts l) =
        ![a.1.counts l,a.2.counts l,b.1.counts l,b.2.counts l] := by
      funext j
      fin_cases j <;> rfl
    rw [he]

/-- All disconnected pairings cancel, even when the slot weights have
arbitrary signs. The surviving count is a natural number. -/
theorem linked_eq (a b : Pair σ) :
    linked a b = a.1.scalar * a.2.scalar * (b.1.scalar * b.2.scalar) * linkedCount a b := by
  rw [linked, contract_four, contract_pair a, contract_pair b, linkedCount,
    Nat.cast_sub (disconnected_le a b), Nat.cast_mul]
  ring

end
end GraphClustering.Cycle.Gamma
