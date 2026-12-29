module

public import CycleLoopBase
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.LinearAlgebra.Matrix.Symmetric

/-! Appendix P, Step 1. Independent sums over the row loops and column
loops in a pair of identically labelled traces. -/

@[expose] public section
noncomputable section
open Matrix Finset
namespace GraphClustering.Cycle

variable {ι κ : Type*} {k : ℕ} [NeZero k] [DecidableEq κ]


/-- The two row indices on the i-th row edge and the two column indices
on the i-th column edge use distinct coordinates of the slot array. -/
private def loopIndices :
    (Fin k × Bool → ι × κ) ≃ (Fin k → (ι × ι) × (κ × κ)) where
  toFun w i := (((w (i,false)).1, (w (i,true)).1), ((w (i,true)).2, (w (i+1,false)).2))
  invFun t p := if p.2 then ((t p.1).1.2, (t p.1).2.1)
      else ((t p.1).1.1, (t (p.1-1)).2.2)
  left_inv w := by
    funext p
    rcases p with ⟨i, _|_⟩ <;> simp
  right_inv t := by
    funext i
    simp


variable [Fintype ι] [Fintype κ]

private def loopTerm (H J : Matrix ι ι ℝ) (t : (ι × ι) × (κ × κ)) : ℝ :=
  if t.2.1 = t.2.2 then H t.1.1 t.1.2 * J t.1.1 t.1.2 else 0

private theorem loopTerm_sum (H : Matrix ι ι ℝ) {J : Matrix ι ι ℝ} (hJ : J.IsSymm) :
    (∑ t : (ι × ι) × (κ × κ), loopTerm H J t) =
      Fintype.card κ * trace (H * J) := by
  simp only [Fintype.sum_prod_type, loopTerm, Fintype.sum_ite_eq,
    sum_const, card_univ, nsmul_eq_mul]
  rw [Matrix.trace, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [diag_apply, Matrix.mul_apply, mul_sum]
  apply sum_congr rfl
  intro j _
  rw [hJ.apply i j]

/-- Summing over slots factors each column loop into a factor p and each
row loop into a factor tr(H J). This includes repeated matrix indices. -/
theorem slotWeight_inner (k : ℕ) [NeZero k] (H : Matrix ι ι ℝ)
    {J : Matrix ι ι ℝ} (hJ : J.IsSymm) :
    ∑ w : Fin k × Bool → ι × κ, slotWeight H w * slotWeight J w =
      (Fintype.card κ : ℝ)^k * trace (H * J)^k := by
  calc
    _ = ∑ t : Fin k → (ι × ι) × (κ × κ), ∏ i, loopTerm H J (t i) := by
      apply Fintype.sum_equiv loopIndices
      intro w
      simp only [slotWeight, ← prod_mul_distrib]
      apply prod_congr rfl
      intro i _
      simp only [loopIndices, Equiv.coe_fn_mk, loopTerm]
      by_cases h : (w (i,true)).2 = (w (i+1,false)).2 <;> simp [h]
    _ = ∏ _i : Fin k, ∑ t : (ι × ι) × (κ × κ), loopTerm H J t :=
      (Fintype.prod_sum (κ := fun _ => (ι × ι) × (κ × κ)) (fun _ : Fin k => loopTerm H J)).symm
    _ = _ := by
      rw [loopTerm_sum H hJ, prod_const, card_univ, Fintype.card_fin, mul_pow]

end GraphClustering.Cycle
end
