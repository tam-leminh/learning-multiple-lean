module

public import CycleDiagEstimate
public import CycleDiagEncode
public import CycleDiagram70

/-! The finite residual bound under the paper's matrix and dimension bounds. -/

@[expose] public section
open Finset Real MeasureTheory
open scoped Classical
namespace GraphClustering.Cycle.Diag
noncomputable section

def diagramCost70 (C : ℝ) := C^3 * costConstant (C^3)

theorem diagramCost70_nonneg {C : ℝ} (hC : 1 ≤ C) : 0 ≤ diagramCost70 C :=
  mul_nonneg (zero_le_one.trans (one_le_pow₀ hC))
    (zero_le_one.trans (costConstant_ge_one (one_le_pow₀ hC)))

def sharpConstant (C : ℝ) := 27 * base C encodeConstant (diagramCost70 C)

theorem sharpConstant_nonneg {C : ℝ} (hC : 1 ≤ C) : 0 ≤ sharpConstant C :=
  mul_nonneg (by norm_num) (base_nonneg (zero_le_one.trans encodeConstant_ge_one)
    (diagramCost70_nonneg hC))

/-- No diagram data are required. This combines the rotation count,
positive lengths, string pairing and the two contractions. -/
theorem sharpEstimate {C : ℝ} (hC : 1 ≤ C) : Estimate C (sharpConstant C) := by
  intro M h L τ ι κ _ _ _ _ _ _ _ _ A mix hL har hA hb hh ha hs
  unfold sharpConstant at hs ⊢
  rw [mul_assoc 27, mul_assoc 27] at hs ⊢
  refine mass_estimate hC hL (zero_le_one.trans encodeConstant_ge_one)
    (diagramCost70_nonneg hC) Fintype.card_pos ha A hA mix hb hh hs
    (fun _ _ hv hr => ⟨traces_le hv hr,runs_le hv hr⟩)
    (residual_count M mix) ?_
  intro k f hv hr
  have pieces (c : Bool) : Nonempty (Pieces (mate k c) f) := by
    apply pieces_exist (mate_inv k c) _ hv.inv
    intro a h
    have hh := mem_reps_iff k c a
    rw [h] at hh
    tauto
  obtain ⟨u⟩ := pieces false
  obtain ⟨v⟩ := pieces true
  have hj := diagramCost70_nonneg hC
  have hn : 1 ≤ (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos (α := ι)
  refine (diagram70 hC hL Fintype.card_pos har A hA k f hv hr u v).trans ?_
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hj _)
  apply mul_le_mul (pow_le_pow_right₀ hL (by omega))
    (Real.rpow_le_rpow_of_exponent_le hn (sub_le_self _ (by positivity)))
    (by positivity) (by positivity)

end
end GraphClustering.Cycle.Diag
