module

public import PathWalkBudget
public import PathWalkCost
public import PathWalkCount

/-! Appendix N. The coefficient bound and all constants for the sum
over patterns are fixed before the graph size and the truncation order. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
namespace GraphClustering.Path.Walk

open Degree Finset MeasureTheory Filter
open scoped Classical

variable {δ B ρ : ℝ}

/-- Uniform control of all bounded local coefficients, including the contribution
from positive-excess patterns and the constant bound for rooted sums. -/
theorem estimates (ℓ : ℕ) [NeZero ℓ] (hδ : 0 < δ) (R : ℝ) (hB : 0 < B)
    (hB' : B < 1) (hρ : 0 < ρ) : Estimates ℓ δ R B ρ := by
  intro K hK H
  let C := max (Pattern.uniformCost δ R B ρ) H
  have hC : Pattern.uniformCost δ R B ρ ≤ C := le_max_left _ _
  have hC₁ : 1 ≤ C := by
    apply le_trans _ hC
    exact (show (1:ℝ) ≤ 2 by norm_num).trans
      ((le_max_left _ _).trans (le_max_left _ _))
  obtain ⟨D,hD,hs⟩ := walk_sums hK hB hB' (Pattern.costConstant_ge_one hC₁ (1+2*K))
  refine ⟨D, hD, ?_⟩
  unfold Uniform
  filter_upwards [hs, eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop (2*C))] with n hsum hn hn'
  intro η τ hη ht hcg Q hprob hQ L hL o a t F hcap hF
  refine hsum L hL o a (fun p => |mu η τ Q o a t F p|) (fun _ => abs_nonneg _) ?_ ?_
  · intro p hp
    rw [mu_eq_zero hF p hp, abs_zero]
  · intro p hp
    exact tuple_cost hδ hη hρ ht hcg hB hB'.le hC hn hn' hK hp hcap
      (controlled_local hF p η Q) fun x g _ =>
        (coeff_integrable hF hδ hη hQ p x g).2.trans (le_max_right _ _)

end GraphClustering.Path.Walk
end
