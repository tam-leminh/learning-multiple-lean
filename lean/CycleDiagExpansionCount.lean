module

public import CycleDiagExpansionTerms
public import CycleDiagWick

/-! Replace the entrywise Wick recursion by labelled matches and
sum the resulting formula at each fixed vector of trace orders. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
namespace GraphClustering.Cycle.Diag.Expansion

open Finset
open scoped Classical

variable {M : ℕ} {τ σ β : Type*} [Fintype τ] [DecidableEq τ]
    [Fintype σ] [DecidableEq σ] [Fintype β] [DecidableEq β]
    {mix : Bool} {k : τ → Order M}

theorem entry_product (s : τ → σ) (w : Pts k → β) (d : Tags k mix) :
    (∏ r, ∏ b, (Multi.crossCount (Multi.byEntry s
      (fun j => Multi.degree (fun x => w ⟨j,x⟩) (d j).val) r b) : ℝ)) =
        multiplicity s w d := by
  have hh := crossCount_card (fun a : Pts k => a.1) (entry s w) (marks d)
  rw [Fintype.prod_prod_type] at hh
  simp only [entry_count] at hh
  unfold multiplicity
  exact_mod_cast hh

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem contraction (A : τ → Coordinate ι κ) (s : τ → σ) (b : τ → ℝ)
    (w : Pts k → ι × κ) (d : Tags k mix) :
    Multi.contract (fun i => Multi.scoreAtom M (A i) mix (s i) (b i)
      ⟨k i, (fun x => w ⟨i,x⟩), d i⟩) =
      ((∏ i, b i) * ∏ i, (A i).c (k i).val / (2 * ((k i).val : ℝ))) *
        (coeffProduct A w d * multiplicity s w d) := by
  rw [← entry_product]
  simp only [Multi.contract, Multi.scoreAtom, prod_mul_distrib, coeffProduct, mul_assoc]

theorem fixed_order (A : τ → Coordinate ι κ) (s : τ → σ) (b : τ → ℝ)
    (k : τ → Order M) (mix : Bool) :
    (∑ u : Choices (ι × κ) k mix, Multi.contract
      (fun i => Multi.scoreAtom M (A i) mix (s i) (b i) ⟨k i, u i⟩)) =
    (∏ i, b i) * ∑ f : Pts k → Pts k,
      if Valid k mix f ∧ Shared s f ∧ True then term A k f else 0 := by
  rw [← Equiv.sum_comp (splitTags (ι × κ) k mix).symm, Fintype.sum_prod_type]
  change (∑ w : Pts k → ι × κ, ∑ d : Tags k mix, Multi.contract
    (fun i => Multi.scoreAtom M (A i) mix (s i) (b i)
      ⟨k i, (fun x => w ⟨i,x⟩), d i⟩)) = _
  simp only [contraction, ← mul_sum]
  rw [sum_weights]
  simp only [term, and_true, mul_sum, mul_ite, mul_zero, mul_assoc]

theorem contraction_sum (M : ℕ) (mix : Bool) (A : τ → Coordinate ι κ)
    (s : τ → σ) (b : τ → ℝ) :
    (∑ t : τ → Multi.ScoreChoice (ι × κ) M mix,
      Multi.contract (fun i => Multi.scoreAtom M (A i) mix (s i) (b i) (t i))) =
      (∏ i, b i) * total M mix A s (fun _ _ => True) := by
  rw [← Equiv.sum_comp (splitOrder (ι × κ) τ M mix).symm, Fintype.sum_sigma, total, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  simpa only [and_true] using! fixed_order A s b k mix

end GraphClustering.Cycle.Diag.Expansion
end
