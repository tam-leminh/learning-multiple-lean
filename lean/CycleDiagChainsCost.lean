module
public import CycleDiagChains

/-! Cost of one connected component. The factor count s equals one plus
the number of internal joins. The first quadratic z is used only for
a single factor between two means. -/

@[expose] public section
noncomputable section
namespace GraphClustering.Cycle.Diag

def chainCost (loop : Bool) (s : ℕ) (D L n z : ℝ) : ℝ :=
  if loop then
    if s = 2 then n else D^(2*s) * n^((s:ℝ)/3)
  else
    if s = 1 then |z| else D^(2*s) * L^2 * n^(((s:ℝ)-2)/3)

end GraphClustering.Cycle.Diag
end
