module
public import CycleDiagChains

/-! Appendix P. Only the factors after the first three of a long loop
or the first two of a long path incur a fourth-root dimension cost. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
namespace GraphClustering.Cycle.Diag

def sharpCost (loop : Bool) (s : ℕ) (D L n z : ℝ) : ℝ :=
  if loop then
    if s = 2 then n else D^s * n^(1 + ((s:ℝ)-3)/4)
  else
    if s = 1 then |z| else D^s * L^2 * n^(((s:ℝ)-2)/4)

end GraphClustering.Cycle.Diag
end
