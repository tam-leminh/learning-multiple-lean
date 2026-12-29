module

public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fin.Basic

/-! Appendix P. A factor joins the two slots of an m-pair. Following f
from each exit leads to the next factor, until an endpoint or a loop closure. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
namespace GraphClustering.Cycle.Diag

universe u

/-- Each component has len + 1 factors. False denotes entry, true exit.
The first and last slots of a path are fixed by f. -/
structure Pieces {α : Type u} (m f : α → α) where
  C : Type u
  [finite : Fintype C]
  len : C → ℕ
  loop : C → Bool
  slots : (Σ c : C, Fin (len c + 1) × Bool) ≃ α
  mate : ∀ c i, m (slots ⟨c,i,false⟩) = slots ⟨c,i,true⟩
  step : ∀ c (i : Fin (len c)), f (slots ⟨c,i.castSucc,true⟩) = slots ⟨c,i.succ,false⟩
  wrap : ∀ c, loop c = true → f (slots ⟨c,Fin.last (len c),true⟩) = slots ⟨c,0,false⟩
  first : ∀ c, loop c = false → f (slots ⟨c,0,false⟩) = slots ⟨c,0,false⟩
  last : ∀ c, loop c = false →
    f (slots ⟨c,Fin.last (len c),true⟩) = slots ⟨c,Fin.last (len c),true⟩

attribute [instance] Pieces.finite

end GraphClustering.Cycle.Diag
end
