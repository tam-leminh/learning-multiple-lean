module

public import UniformDyadicCost
public import PathColorDP

/-! Recover the propensity from the fitted pair and the one-hot draw. -/

@[expose] public section
namespace GraphClustering.UniformDyadic

open Degree NetEval
variable {ℓ : ℕ} {δ R : ℝ}

abbrev AuxSlot (ℓ : ℕ) := Fin ℓ ⊕ Fin ℓ ⊕ Fin ℓ

noncomputable def auxInput (θ : Param ℓ) (z : Fin ℓ → ℝ) : AuxSlot ℓ → ℝ :=
  Sum.elim θ.1 (Sum.elim θ.2 z)

def meanExpr (ℓ : ℕ) : Expr (AuxSlot ℓ) :=
  sumExpr ℓ fun i => .mul (.var (.inl i)) (.var (.inr (.inl i)))

def auxExpr (ℓ : ℕ) : Expr (AuxSlot ℓ) :=
  .div (sumExpr ℓ fun i => .mul (.var (.inr (.inr i))) (.var (.inr (.inl i)))) (meanExpr ℓ)

theorem meanExpr_eval (θ : Param ℓ) (z : Fin ℓ → ℝ) :
    (meanExpr ℓ).eval (auxInput θ z) = mean θ := by
  rw [meanExpr,sumExpr_eval]
  rfl

theorem auxExpr_eval (θ : Param ℓ) (i : Fin ℓ) :
    (auxExpr ℓ).eval (auxInput θ (Path.Color.hot i)) = θ.2 i / mean θ := by
  rw [auxExpr,Expr.eval,sumExpr_eval,meanExpr_eval]
  simp [Path.Color.hot,Expr.eval,auxInput]

theorem auxExpr_safe [NeZero ℓ] {θ : Param ℓ} (hδ : 0 < δ) (hθ : InBox δ R θ)
    (z : Fin ℓ → ℝ) : (auxExpr ℓ).safe (auxInput θ z) := by
  rw [auxExpr,Expr.safe,meanExpr_eval]
  exact ⟨sumExpr_safe fun _ => ⟨trivial,trivial⟩,
    sumExpr_safe fun _ => ⟨trivial,trivial⟩,mean_pos hδ hθ⟩

theorem auxExpr_ops (ℓ : ℕ) : (auxExpr ℓ).ops ≤ 8*ℓ+3 := by
  rw [auxExpr,Expr.ops,meanExpr]
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add
    (sumExpr_ops (a := 3) (fun _ => le_rfl)) (sumExpr_ops (a := 3) (fun _ => le_rfl))) _)
  omega

end GraphClustering.UniformDyadic
