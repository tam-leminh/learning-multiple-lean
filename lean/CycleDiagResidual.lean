module

public import CycleDiagEstimate
public import CycleDiagEncode
public import CycleDiagCost

/-! The finite residual bound under the paper's matrix and dimension bounds. -/

@[expose] public section
open Finset Real MeasureTheory
open scoped Classical
namespace GraphClustering.Cycle.Diag
noncomputable section

def constant (C : ℝ) := 27 * base C encodeConstant (costConstant C)

theorem constant_nonneg {C : ℝ} (hC : 1 ≤ C) : 0 ≤ constant C :=
  mul_nonneg (by norm_num) (base_nonneg (zero_le_one.trans encodeConstant_ge_one)
    (zero_le_one.trans (costConstant_ge_one hC)))

/-- No diagram data are required. This combines the rotation count,
positive lengths, string pairing and the two contractions. -/
theorem estimate {C : ℝ} (hC : 1 ≤ C) : Estimate C (constant C) := by
  intro M h L τ ι κ _ _ _ _ _ _ _ _ A mix hL har hA hb hh ha hs
  unfold constant at hs ⊢
  rw [mul_assoc 27, mul_assoc 27] at hs ⊢
  refine mass_estimate hC hL (zero_le_one.trans encodeConstant_ge_one)
    (zero_le_one.trans (costConstant_ge_one hC)) Fintype.card_pos ha A hA mix hb hh hs
    (fun _ _ hv hr => ⟨traces_le hv hr,runs_le hv hr⟩)
    (residual_count M mix) ?_
  intro k f hv hr
  exact raw_le hC hL Fintype.card_pos har A hA k f hv (ends_false hv hr)
    (ends_true hv hr) (traces_le hv hr) (runs_le hv hr)

end
end GraphClustering.Cycle.Diag
