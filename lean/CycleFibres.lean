module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Logic.Equiv.Basic

/-!
Appendix P, Lean Lemma 22, Step 1. Count matchings between two sets of
positions that pair only equal entries.
-/

@[expose] public section

namespace GraphClustering.Cycle

variable {α β : Type*}

/-- A permutation matching the labels is a choice of a bijection for each label. -/
def fibrePermEquiv (w v : α → β) :
    {σ : Equiv.Perm α // w ∘ σ = v} ≃ (∀ b, {a // v a = b} ≃ {a // w a = b}) where
  toFun σ b := σ.val.subtypeEquiv fun a => by
    change v a = b ↔ (w ∘ σ.val) a = b
    rw [σ.property]
  invFun e := ⟨Equiv.ofFiberEquiv e, funext (Equiv.ofFiberEquiv_map e)⟩
  left_inv σ := Subtype.ext (Equiv.ext fun _ => rfl)
  right_inv e := by
    funext b
    apply Equiv.ext
    rintro ⟨a, rfl⟩
    rfl

/-- Each label of multiplicity r admits r! pairings when the multiplicities
agree. If any multiplicities differ there is no matching permutation. -/
theorem sum_perm_fibre_card [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (w v : α → β) :
    (∑ σ : Equiv.Perm α, if w ∘ σ = v then (1 : ℝ) else 0) =
      if (∀ b, Fintype.card {a // w a = b} = Fintype.card {a // v a = b}) then
        ∏ b, ((Fintype.card {a // w a = b}).factorial : ℝ)
      else 0 := by
  split_ifs with h
  · rw [Finset.sum_boole, ← Fintype.card_subtype, Fintype.card_congr (fibrePermEquiv w v),
      Fintype.card_pi, Nat.cast_prod]
    refine Finset.prod_congr rfl fun b _ => ?_
    rw [Fintype.card_equiv (Fintype.equivOfCardEq (h b).symm), h b]
  · apply Finset.sum_eq_zero
    intro σ _
    exact ite_eq_right fun hσ =>
      h fun b => Fintype.card_congr ((fibrePermEquiv w v ⟨σ, hσ⟩ b).symm)

end GraphClustering.Cycle
