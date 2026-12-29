module

public import PathWalkDeltaBase
public import PathWalkAux

/-! Appendix N (38). Endpoint weights use the same auxiliary tables
before and after deletion, indexed by the appropriate degrees. -/

@[expose] public section
noncomputable section
namespace GraphClustering.Path.Walk
open Degree Finset
open scoped Classical

variable {j n L D ℓ : ℕ}

def signSqrt (x : Fin n → Label ℓ) (g : Graph n) (u : Aux n ℓ) (v : Fin n) : ℝ :=
  (if (x v).2 then 1 else -1) * Real.sqrt ((u v).2 ((u v).1 (Basis.degIdx g v)))

def W (opened : Bool) (r : Basis.Word (j+1) D L) (p : Fin (j+1) → Seg n L)
    (x : Fin n → Label ℓ) (g : Graph n) (u : Aux n ℓ) : ℝ :=
  connector opened p (signSqrt x g u) * ∏ k, flag (Degree.degree g) (r k) (p k)

def Wdeleted (opened : Bool) (r : Basis.Word (j+1) D L) (p : Fin (j+1) → Seg n L)
    (x : Fin n → Label ℓ) (g : Graph n) (u : Aux n ℓ) (i : Fin n) : ℝ :=
  connector opened p (signSqrt x (deleteVertex g i) u) *
    ∏ k, if hit (p k) i then 0 else flag (Degree.degree (deleteVertex g i)) (r k) (p k)

def Wraw (opened : Bool) (e : Fin (j+1) → Candidate) (p : Fin (j+1) → Seg n L)
    (x : Fin n → Label ℓ) (g : Graph n) (u : Aux n ℓ) : ℝ :=
  connector opened p (signSqrt x g u) * ∏ k, coeff (Degree.degree g) (e k) (p k)

/-- A hit already places the deleted vertex on the walk. Otherwise
retain exactly the slots with an incident edge to the deleted vertex. -/
def selected (p : Fin (j+1) → Seg n L) (i : Fin n) (g : Graph n) : Mask (j+1) :=
  if ∃ k, hit (p k) i then ∅
  else univ.filter fun z => g (edge i (side (p z.1) z.2)) = true

/-- The mask fixes all endpoint incidences, including repeated endpoints.
Only the selected mask contributes to the difference. -/
def delta (opened : Bool) (r : Basis.Word (j+1) D L) (p : Fin (j+1) → Seg n L)
    (i : Fin n) (a : Mask (j+1)) (x : Fin n → Label ℓ) (g : Graph n) (u : Aux n ℓ) : ℝ :=
  if Good p (some i) a ∧ a = selected p i g then
    W opened r p x g u - Wdeleted opened r p x g u i
  else 0

end GraphClustering.Path.Walk
end
