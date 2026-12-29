module

public import CycleFactor

/-! Appendix P, Step 2. A single alternating component of a matching
contributes one ordered chain of matrices. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
namespace GraphClustering.Cycle.Diag

open Matrix Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ℕ}

/-- A loop identifies the two ends. A path tests the two unpaired ends
against their respective signal directions. -/
def contract (loop : Bool) (M : Fin s → Matrix ι ι ℝ) (u v : ι → ℝ) : ℝ :=
  ∑ x : Fin (s+1) → ι,
    (if loop then (if x 0 = x (Fin.last s) then 1 else 0) else u (x 0) * v (x (Fin.last s))) *
      ∏ i : Fin s, M i (x i.castSucc) (x i.succ)

end GraphClustering.Cycle.Diag
end
