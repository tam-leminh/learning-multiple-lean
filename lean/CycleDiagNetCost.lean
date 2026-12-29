module

public import CycleDiagNetBase
public import CycleDiagComponentsBase
public import CycleDiagChains

/-! Contractions of a single connected component and the cost assigned
to each slot in the product bound of Appendix P. -/

@[expose] public section
noncomputable section
namespace GraphClustering.Cycle.Diag
open Matrix Finset

variable {α τ ι : Type*} [Fintype ι] [DecidableEq ι]

def component {m f : α → α} (p : Pieces m f) (t : α → τ)
    (H : τ → Matrix ι ι ℝ) (X : τ → ι → ℝ) (c : p.C) : ℝ :=
  contract (p.loop c) (fun i => H (t (p.slots ⟨c,i,false⟩)))
    (X (t (p.slots ⟨c,0,false⟩)))
    (X (t (p.slots ⟨c,Fin.last (p.len c),true⟩)))

def slotCost [DecidableEq α] (t : α → τ) (m f : α → α)
    (H : τ → Matrix ι ι ℝ) (X : τ → ι → ℝ) (D L : ℝ) (a : α) : ℝ :=
  if f (m a) ≠ m (f a) then
    if f a = a then D * L * (Fintype.card ι : ℝ)^(-(1:ℝ)/6)
    else D * (Fintype.card ι : ℝ)^((1:ℝ)/6)
  else if f a = a then |X (t a) ⬝ᵥ (H (t a) *ᵥ X (t a))|^((1:ℝ)/2)
    else (Fintype.card ι : ℝ)^((1:ℝ)/4)

end GraphClustering.Cycle.Diag
end

