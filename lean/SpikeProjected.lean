module

public import SpikeWeight

/-! The weighted noise remaining after exposure of one column. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real InnerProductSpace ContinuousLinearMap
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
open GraphClustering.Probe
namespace GraphClustering.Spike

variable {n p : ℕ}


namespace Spectrum

variable (d : Spectrum n) (s : ℝ) (q : E p)

def projected (G : Rect n p) := d.weighted s (G - rankOne ℝ (G q) q)

theorem weighted_cont : Continuous (d.weighted (p:=p) s) := by
  unfold weighted
  fun_prop

theorem projected_cont : Continuous (d.projected s q) := by
  apply (d.weighted_cont s).comp
  fun_prop

theorem projected_kill (hq : ‖q‖ = 1) (G : Rect n p) :
    d.projected s q G q = 0 := by
  rw [projected,weighted,smul_apply,comp_apply,sub_apply,rankOne_apply,
    real_inner_self_eq_norm_sq,hq,one_pow,one_smul,sub_self,map_zero,smul_zero]

theorem projected_eq (G : Rect n p) : d.projected s q G =
    d.weighted s G - rankOne ℝ (d.weighted s G q) q := by
  ext1 x
  rw [projected,weighted,weighted,smul_apply,comp_apply,sub_apply,rankOne_apply,
    map_sub,map_smul,smul_sub,sub_apply,smul_apply,comp_apply,rankOne_apply,
    smul_apply,comp_apply,smul_comm]

theorem projected_erase (hq : ‖q‖ = 1) (G : Rect n p) :
    d.projected s q (G - rankOne ℝ (G q) q) = d.projected s q G := by
  rw [projected,sub_apply,rankOne_apply,real_inner_self_eq_norm_sq,hq,
    one_pow,one_smul,sub_self,map_zero,zero_apply,sub_zero]
  rfl

end Spectrum

end GraphClustering.Spike
end
