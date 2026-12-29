module

public import PathWalkBase

/-! The two leading observables under the comparison measure. -/

@[expose] public section
noncomputable section
namespace GraphClustering.Path.Walk
open Finset MeasureTheory Degree PairTest
open scoped Classical

variable {ℓ n L : ℕ}

def observedPiece (η : Param ℓ) (e : Candidate) (v : Vertex n ℓ) (s : Seg n L) : ℝ :=
  weight η (swapLabels v.1.1 v.1.2.2) v.1.2.1 e.t s *
    coeff (Degree.degree v.1.2.1) e s

def leadingTrace (η : Param ℓ) (e f : Candidate) (L : ℕ) (v : Vertex n ℓ) : ℝ :=
  (∑ s : Seg n L, observedPiece η e v s * observedPiece η f v s) / n

def leadingOpen (η : Param ℓ) (e : Candidate) (L : ℕ) (v : Vertex n ℓ) : ℝ :=
  ∑ s : Seg n L, observedPiece η e v s *
    (vertexSignal v.1.1 v.2 (start s) * vertexSignal v.1.1 v.2 (stop s))

end GraphClustering.Path.Walk
end
