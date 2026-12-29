module

public import PathWalkBase

/-! Endpoint constraints in the walk expansion of the basis word. The
normalizing factor 1/n is external to both types of connector. -/

@[expose] public section
noncomputable section
namespace GraphClustering.Path.Walk
open Degree Finset
open scoped Classical

variable {j n L D : ℕ}

def Linked (p : Fin (j+1) → Seg n L) : Prop :=
  ∀ k : Fin j, stop (p k.castSucc) = start (p k.succ)

def connector (opened : Bool) (p : Fin (j+1) → Seg n L) (z : Fin n → ℝ) : ℝ :=
  if Linked p then
    if opened then z (start (p 0)) * z (stop (p (Fin.last j)))
    else if start (p 0) = stop (p (Fin.last j)) then 1 else 0
  else 0

def flag (d : Fin n → ℕ) (r : Basis.Index D L) (s : Seg n L) : ℝ :=
  if s.1 = r.2 ∧ d (start s) = r.1.1.val ∧ d (stop s) = r.1.2.val then 1 else 0

end GraphClustering.Path.Walk
end
