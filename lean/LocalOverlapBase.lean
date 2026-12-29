module

public import LocalBase

/-! Overlapping simple paths and the sum bound for fixed orders. -/
@[expose] public section
noncomputable section
namespace GraphClustering.LocalLaw
open Degree Finset

variable {j k n : ℕ}

abbrev Placement (j n : ℕ) := Fin (j + 1) ↪ Fin n

def SharesVertex (f : Placement j n) (g : Placement k n) : Prop :=
  ∃ i l, f i = g l

def DifferentPaths (f : Placement j n) (g : Placement k n) : Prop :=
  f 0 = g 0 ∧ f (Fin.last j) = g (Fin.last k) ∧
    (j ≠ k ∨ ∃ (i : Fin (j+1)) (l : Fin (k+1)), i.val = l.val ∧ f i ≠ g l)

instance sharesVertexDecidable (f : Placement j n) (g : Placement k n) :
    Decidable (SharesVertex f g) := by unfold SharesVertex; infer_instance

instance differentPathsDecidable (f : Placement j n) (g : Placement k n) :
    Decidable (DifferentPaths f g) := by unfold DifferentPaths; infer_instance

def pathVertices (f : Placement j n) : Finset (Fin n) := univ.image f

def pathEdge (f : Placement j n) (i : Fin j) : Edge n := sortEdge (f i.castSucc) (f i.succ)

def overlapConst (j k : ℕ) (C : ℝ) : ℝ :=
  ((j + k + 3 : ℕ) : ℝ) * ((j + k + 2 : ℕ) : ℝ) ^ (j+k+2) * (1 + C) ^ (j+k)

end GraphClustering.LocalLaw
end
