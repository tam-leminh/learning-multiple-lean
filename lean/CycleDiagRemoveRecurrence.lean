module

public import CycleDiagRemovePair

/-! The recursion for summing out complete pairs. First partition the
labelled sum by a partner. Factoring each separated term reduces the
recursion to the comparison quadratic form and two fewer labels. -/

@[expose] public section
open Finset
open scoped Classical
namespace GraphClustering.Cycle.Diag.Remove
noncomputable section

variable {ι κ σ I : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [Fintype I]

theorem by_partner {τ : Type} [Fintype τ] [DecidableEq τ] (i : τ)
    (M : ℕ) (A : I → Coordinate ι κ) (s : I → σ) (b : I → ℝ) :
    labelled τ M A s b =
      ∑ j : Partner i, ∑ labels : τ → I, (∏ u, b (labels u)) *
        total M false (A ∘ labels) (s ∘ labels) (fun k f =>
          separates i j k f ∧ ∀ v, ¬ ∃ x c, Break k f c ⟨v,x⟩) := by
  rw [labelled]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [split_total i, mul_sum]

variable [DecidableEq σ] [Nonempty ι] [Nonempty κ]

theorem of_factor (M : ℕ) (A : I → Coordinate ι κ) (s : I → σ) (b : I → ℝ)
    (hfactor : ∀ {τ : Type} [Fintype τ] [DecidableEq τ] (i : τ) (j : Partner i),
      (∑ labels : τ → I, (∏ u, b (labels u)) *
        total M false (A ∘ labels) (s ∘ labels) (fun k f =>
          separates i j k f ∧ ∀ v, ¬ ∃ x c, Break k f c ⟨v,x⟩)) =
      labelled Bool M A s b * labelled (Rest i j) M A s b)
    (h : ℕ) (τ : Type) [Fintype τ] [DecidableEq τ] (hcard : Fintype.card τ = h) :
    labelled τ M A s b = Multi.removed (Multi.comparisonVar M A s b) h 0 := by
  induction h using Nat.strong_induction_on generalizing τ with
  | ind h ih =>
    by_cases hh : h = 0
    · subst h
      let _ : IsEmpty τ := Fintype.card_eq_zero_iff.mp hh
      rw [labelled_empty, hh]
      norm_num [Multi.removed, Multi.paired, Nat.doubleFactorial]
    have hpos := Nat.pos_of_ne_zero hh
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp (hcard.symm ▸ hpos : 0 < Fintype.card τ)
    let q := Multi.comparisonVar M A s b
    rw [by_partner i]
    calc
      _ = ∑ _ : Partner i, q * Multi.removed q (h-2) 0 := by
        refine sum_congr rfl fun j _ => ?_
        have hrest := (card_rest i j).trans hcard
        have hrec := ih (h-2) (by omega) (Rest i j) (by omega)
        rw [hfactor, labelled_pair, hrec]
      _ = _ := by
        rw [sum_const, nsmul_eq_mul, card_univ, card_partner, hcard, removed_step q hpos]

end
end GraphClustering.Cycle.Diag.Remove
