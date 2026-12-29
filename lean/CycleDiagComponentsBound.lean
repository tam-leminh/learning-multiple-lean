module

public import CycleDiagComponentsCost
public import CycleDiagChainsBound

/-! Appendix P. Bound the sum of index assignments in one component
by the product of its slot costs. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
namespace GraphClustering.Cycle.Diag

open Matrix Finset

variable {α τ ι : Type*} [DecidableEq α] [Fintype ι] [DecidableEq ι]
    {m f : α → α} {D L : ℝ}

theorem component_bound (p : Pieces m f) (t : α → τ) (H : τ → Matrix ι ι ℝ)
    (X : τ → ι → ℝ) (c : p.C)
    (hmi : Function.Involutive m) (hfi : Function.Involutive f)
    (hm : ∀ a, t (m a) = t a) (hf : ∀ a, f a ≠ a → t (f a) ≠ t a)
    (hn : 0 < Fintype.card ι) (hD : 1 ≤ D) (hL : 1 ≤ L)
    (hH : ∀ i, (H i).IsSymm) (h2 : ∀ i, ((H i)^2).trace = Fintype.card ι)
    (h4 : ∀ i, ((H i)^4).trace ≤ D * Fintype.card ι)
    (hX : ∀ i, Real.sqrt ((H i *ᵥ X i) ⬝ᵥ (H i *ᵥ X i)) ≤ D * L) :
    |component p t H X c| ≤ ∏ i : Fin (p.len c+1),
      (slotCost t m f H X D L (p.slots ⟨c,i,false⟩) *
        slotCost t m f H X D L (p.slots ⟨c,i,true⟩)) :=
  (chain_component_bound p t H X c hm (p.loop_pos t hm hf c) hn hD hL hH h2 h4 hX).trans_eq
    (chainCost_eq_prod p t H X c D L hmi hfi hm hf hn)

end GraphClustering.Cycle.Diag
end
