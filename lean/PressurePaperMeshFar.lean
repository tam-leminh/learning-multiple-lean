module

public import PressureOriginalMeshFar

/-! The subexponential factor for the far fields after undoing the histogram tilt. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Real
namespace GraphClustering.PairCount.Paper

/-- The distant-overlap estimate is uniform in the interaction margin. -/
def farCost (_δ K : ℝ) (l : ℕ) := exp ((7+2*K)*√l)

theorem farCost_pos {δ : ℝ} (_hd : 0 < δ) (K : ℝ) (l : ℕ) : 0 < farCost δ K l :=
  Real.exp_pos _

end GraphClustering.PairCount.Paper
end
