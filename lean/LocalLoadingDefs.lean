module

public import LocalAtom

@[expose] public section
noncomputable section
open Finset MeasureTheory GraphClustering.Degree GraphClustering.PairTest
open scoped Classical

namespace GraphClustering.LocalLaw

variable {ℓ n : ℕ}

/-- A single embedding's contribution to the count or the signed statistic. -/
def term (signal : Bool) (a : Atom) (f : Place a n) (v : Vertex n ℓ) : ℝ :=
  if signal then hit a f v.1.2.1 * signedRoot v (f 0) * signedRoot v (f (Fin.last a.1))
  else hit a f v.1.2.1

end GraphClustering.LocalLaw
end
