module

public import CycleFibres
public import Mathlib.Algebra.MvPolynomial.Basic

/-!
Appendix P, Lean Lemma 22, Step 1. The exponent of an entry in a trace
monomial counts the positions occupied by that entry.
-/

@[expose] public section

namespace GraphClustering.Cycle

variable {α β : Type*} [Fintype α]

/-- The multiplicities of the entries indexed by the positions in w. -/
noncomputable def slotDegree (w : α → β) : β →₀ ℕ :=
  ∑ a, Finsupp.single (w a) 1

theorem slotDegree_apply [DecidableEq β] (w : α → β) (b : β) :
    slotDegree w b = Fintype.card {a // w a = b} := by
  change FunLike.evalAddMonoidHom (β →₀ ℕ) b (∑ a, Finsupp.single (w a) (1 : ℕ)) = _
  rw [map_sum, Fintype.card_subtype]
  change ∑ a, (Finsupp.single (w a) (1 : ℕ)) b = _
  simp only [Finsupp.single_apply, Finset.sum_boole, Nat.cast_id, eq_comm]

theorem slotPolynomial_eq (w : α → β) (c : ℝ) :
    MvPolynomial.C c * ∏ a, MvPolynomial.X (w a) =
      MvPolynomial.monomial (slotDegree w) c := by
  rw [slotDegree, MvPolynomial.monomial_sum_index]
  rfl

/-- A permutation pairing the positions exists precisely when the two
monomials have the same exponent vector. -/
theorem sum_perm_slotDegree [Fintype β] [DecidableEq α] [DecidableEq β] (w v : α → β) :
    (∑ σ : Equiv.Perm α, if w ∘ σ = v then (1 : ℝ) else 0) =
      if slotDegree w = slotDegree v then ∏ b, ((slotDegree w b).factorial : ℝ) else 0 := by
  rw [sum_perm_fibre_card]
  simp only [Finsupp.ext_iff, slotDegree_apply]

end GraphClustering.Cycle
