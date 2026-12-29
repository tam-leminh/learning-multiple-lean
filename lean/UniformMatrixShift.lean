module

public import UniformMatrixBase

/-! Numerator matrix entries at two integer interpolation nodes. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
namespace GraphClustering.Cycle.Compute
open GraphClustering.Uniform Matrix

variable {X ι κ : Type} [DecidableEq ι] [DecidableEq κ] {B k : ℕ}

def shiftNode (y : ι × κ → Expr X) (z t : Fin (k+1)) :
    ι ⊕ κ → ι ⊕ κ → Expr X
  | .inl i, .inl j => if i = j then .nat z.val else .nat 0
  | .inr i, .inr j => if i = j then .nat t.val else .nat 0
  | .inl i, .inr j => y (i,j)
  | .inr j, .inl i => y (i,j)

theorem eval_shiftNode (x : X → ℝ) (y : ι × κ → Expr X) (z t : Fin (k+1)) (i j : ι ⊕ κ) :
    Expr.eval x (shiftNode y z t i j) =
      (mirror (fun e => Expr.eval x (y e)) + (z.val:ℝ) • leftMark + (t.val:ℝ) • rightMark :
        Marks ι κ → ℝ) (i,j) := by
  cases i <;> cases j <;>
    simp [shiftNode,mirror,leftMark,rightMark,Expr.eval,apply_ite] <;> split <;> simp_all

theorem safe_shiftNode (x : X → ℝ) (y : ι × κ → Expr X) (z t : Fin (k+1)) (i j : ι ⊕ κ)
    (hy : ∀ e, Expr.safe x (y e)) : Expr.safe x (shiftNode y z t i j) := by
  cases i <;> cases j <;> simp [shiftNode,apply_ite,Expr.safe,hy]

theorem cost_shiftNode (y : ι × κ → Expr X) (hy : ∀ e, Expr.cost (y e) ≤ 5*B)
    (hk : k+1 ≤ B) (z t : Fin (k+1)) (i j : ι ⊕ κ) :
    Expr.cost (shiftNode y z t i j) ≤ 6*B+1 := by
  have hv (e : ι × κ) : Expr.cost (y e) ≤ 6*B+1 := (hy e).trans (by omega)
  cases i <;> cases j <;> simp [shiftNode,apply_ite,Expr.cost,hv] <;>
    split <;> omega

variable [Fintype ι] [Fintype κ] [Ordered ι] [Ordered κ]

def shiftedExpr (H : ι → ι → Expr X) (y : ι × κ → Expr X)
    (z t : Fin (k+1)) (i j : ι ⊕ κ) : Expr X :=
  entryProduct (diagExpr κ H) (shiftNode y z t) i j

theorem eval_shiftedExpr (x : X → ℝ) (H : ι → ι → Expr X) (y : ι × κ → Expr X)
    (z t : Fin (k+1)) (i j : ι ⊕ κ) :
    Expr.eval x (shiftedExpr H y z t i j) =
      shifted (Matrix.of fun i j => Expr.eval x (H i j)) (fun e => Expr.eval x (y e))
        z.val t.val i j := by
  simp only [shiftedExpr,eval_entryProduct,eval_diagExpr,eval_shiftNode,
    shifted,Matrix.mul_apply,Matrix.of_apply]

theorem safe_shiftedExpr (x : X → ℝ) (H : ι → ι → Expr X) (y : ι × κ → Expr X)
    (z t : Fin (k+1)) (i j : ι ⊕ κ)
    (hH : ∀ i j, Expr.safe x (H i j)) (hy : ∀ e, Expr.safe x (y e)) :
    Expr.safe x (shiftedExpr H y z t i j) :=
  safe_entryProduct x _ _ i j (fun i j => safe_diagExpr x H i j hH)
    (fun i j => safe_shiftNode x y z t i j hy)

theorem cost_shiftedExpr (H : ι → ι → Expr X) (y : ι × κ → Expr X)
    (hB : 10 ≤ B) (hα : 2*(Fintype.card ι + Fintype.card κ) ≤ B)
    (hH : ∀ i j, Expr.cost (H i j) ≤ B) (hy : ∀ e, Expr.cost (y e) ≤ 5*B)
    (hk : k+1 ≤ B) (z t : Fin (k+1)) (i j : ι ⊕ κ) :
    Expr.cost (shiftedExpr H y z t i j) ≤ B^3 :=
  cost_entryProduct _ _ hB (by rw [Fintype.card_sum]; omega)
    (cost_diagExpr H hB hH) (cost_shiftNode y hy hk z t) i j

end GraphClustering.Cycle.Compute
