module

public import NetFit
public import Mathlib.Data.Finset.Sort

/-! Explicit enumeration of every code and a computable lexicographic tie test. -/

@[expose] public section
open Finset GraphClustering.NetFit
namespace GraphClustering.UniformGrid

variable {ℓ d n : ℕ} [NeZero ℓ]

/-- Compare the two digit blocks directly, using the least different digit. -/
def precedes (i j : Index ℓ d n) : Prop := tie i ≤ tie j

instance precedesDec : DecidableRel (precedes (ℓ := ℓ) (d := d) (n := n)) := by
  intro i j
  refine decidable_of_iff (¬ ((∃ k, (∀ l, l < k → j.1 l = i.1 l) ∧ j.1 k < i.1 k) ∨
    (j.1 = i.1 ∧ ∃ k, (∀ l, l < k → j.2 l = i.2 l) ∧ j.2 k < i.2 k))) ?_
  rw [precedes,← not_lt,tie,tie,Prod.Lex.lt_iff]
  simp only [ofLex_toLex,Equiv.apply_eq_iff_eq]
  rfl

instance precedesTrans : IsTrans (Index ℓ d n) precedes where
  trans i j k hi hj := le_trans (a := tie i) (b := tie j) (c := tie k) hi hj

instance precedesTotal : Std.Total (precedes (ℓ := ℓ) (d := d) (n := n)) where
  total i j := le_total (tie i) (tie j)

instance precedesAnti : Std.Antisymm (precedes (ℓ := ℓ) (d := d) (n := n)) where
  antisymm i j hi hj := by
    have h : tie i = tie j := le_antisymm hi hj
    simpa [tie,Prod.ext_iff] using h

def codes (ℓ d n : ℕ) [NeZero ℓ] : List (Index ℓ d n) := univ.sort precedes

theorem codes_length (ℓ d n : ℕ) [NeZero ℓ] :
    (codes ℓ d n).length = NetFit.count ℓ d n := by
  rw [codes,Finset.length_sort,card_univ,code_card]
  rfl

theorem codes_nodup (ℓ d n : ℕ) [NeZero ℓ] :
    (codes ℓ d n).Nodup := univ.sort_nodup _

theorem codes_enum (ℓ d n : ℕ) [NeZero ℓ] :
    (codes ℓ d n).toFinset = univ := univ.sort_toFinset _

end GraphClustering.UniformGrid
