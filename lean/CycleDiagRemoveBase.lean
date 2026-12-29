module

public import CycleDiag

/-! Cutting out two designated trace labels leaves a finite type with
two fewer elements. The comparison weight obeys the same two-step
recursion, including the case of an odd number of labels. -/

@[expose] public section
open Finset
open scoped Classical
namespace GraphClustering.Cycle.Diag
noncomputable section

namespace Remove

variable {τ : Type} [DecidableEq τ]

abbrev Partner (i : τ) := {j : τ // j ≠ i}

abbrev Rest (i : τ) (j : Partner i) := {u : τ // ¬(u = i ∨ u = j.val)}

def two (i : τ) (j : Partner i) : Bool ≃ {u : τ // u = i ∨ u = j.val} where
  toFun c := if c then ⟨j.val, .inr rfl⟩ else ⟨i, .inl rfl⟩
  invFun u := if u.val = i then false else true
  left_inv := by intro c; cases c <;> simp [j.property]
  right_inv := by
    rintro ⟨u,h⟩
    rcases h with h|h <;> subst u <;> simp [j.property]

def splitPair (i : τ) (j : Partner i) : Bool ⊕ Rest i j ≃ τ :=
  (Equiv.sumCongr (two i j) (Equiv.refl (Rest i j))).trans
    (Equiv.sumCompl (fun u => u = i ∨ u = j.val))

theorem left_iff (i : τ) (j : Partner i) (u : τ) :
    ((splitPair i j).symm u).isLeft = true ↔ u = i ∨ u = j.val := by
  obtain ⟨v,rfl⟩ := (splitPair i j).surjective u
  rw [Equiv.symm_apply_apply]
  rcases v with c|v
  · exact iff_of_true rfl ((two i j) c).property
  · exact iff_of_false Bool.false_ne_true v.property

variable [Fintype τ]

theorem card_partner (i : τ) : Fintype.card (Partner i) = Fintype.card τ - 1 := by
  change Fintype.card {u : τ // ¬u = i} = _
  rw [Fintype.card_subtype_compl (fun u => u = i)]
  simp

theorem card_rest (i : τ) (j : Partner i) :
    2 + Fintype.card (Rest i j) = Fintype.card τ := by
  simpa only [Fintype.card_sum, Fintype.card_bool] using
    Fintype.card_congr (splitPair i j)

theorem removed_step (q : ℝ) {h : ℕ} (hh : 0 < h) :
    Multi.removed q h 0 = ((h-1 : ℕ) : ℝ) * (q * Multi.removed q (h-2) 0) := by
  rcases h with _|_|h
  · omega
  · norm_num [Multi.removed]
  · have e : Even (h + 2) ↔ Even h := by rw [Nat.even_add]; simp
    change Multi.removed q (h+2) 0 = ((h+2-1 : ℕ) : ℝ) * (q * Multi.removed q (h+2-2) 0)
    rw [Nat.add_sub_cancel h 2, Multi.removed, Multi.removed, Nat.sub_zero, Nat.sub_zero]
    by_cases he : Even h
    · obtain ⟨m, rfl⟩ := he
      have h₂ : Even (m+m) := ⟨m,rfl⟩
      rw [ite_eq_left (e.mpr h₂), ite_eq_left h₂, Multi.paired, Multi.paired,
        show (m+m+2)/2 = m+1 by omega, show (m+m)/2 = m by omega,
        show 2*(m+1)-1 = 2*m+1 by omega, Nat.doubleFactorial_add_one,
        show m+m+2-1 = 2*m+1 by omega, Nat.cast_mul, pow_succ]
      ring
    · simp [e, he]

end Remove
end
end GraphClustering.Cycle.Diag
