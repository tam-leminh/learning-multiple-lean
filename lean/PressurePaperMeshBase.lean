module

public import PressureOriginalMesh
public import PressurePaperMeshFar
public import PressurePaperPairCost

/-! The near-zero prefactor combines the central histogram and field integral bounds. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Real GraphClustering.PairCount.Original
namespace GraphClustering.PairCount.Paper

def localCost (δ K L h₀ : ℝ) :=
  coreCost δ K (tanh (h₀/2)) * meshConstant δ L

theorem localCost_pos {δ : ℝ} (hd : 0 < δ) (K L h₀ : ℝ) : 0 < localCost δ K L h₀ := by
  exact mul_pos (coreCost_pos K hd (Real.tanh_lt_one (h₀/2)))
    (div_pos (Real.exp_pos _) (by norm_num))

end GraphClustering.PairCount.Paper
end
