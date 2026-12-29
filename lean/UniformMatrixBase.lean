module

public import UniformExpr
public import CycleComputeMarked
public import Mathlib.Order.Sum.Order

/-! Ordered scalar expressions for block matrices in the cycle tables. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section

namespace GraphClustering.Uniform.Ordered

instance {I J : Type} [Ordered I] [Ordered J] : Ordered (I ⊕ J) :=
  let _ := Ordered.order (I := I)
  let _ := Ordered.order (I := J)
  ⟨LinearOrder.lift' (fun x => toLex x) toLex.injective⟩

end GraphClustering.Uniform.Ordered

namespace GraphClustering.Cycle.Compute
open GraphClustering.Uniform Matrix

variable {X α ι κ : Type} {B : ℕ}

section Product

variable [Fintype α] [Ordered α]

/-- One entry of a dense product, summing over the ordered middle index. -/
def entryProduct (A D : α → α → Expr X) (i j : α) : Expr X :=
  Expr.sum fun u => .mul (A i u) (D u j)

theorem eval_entryProduct (x : X → ℝ) (A D : α → α → Expr X) (i j : α) :
    Expr.eval x (entryProduct A D i j) =
      ∑ u, Expr.eval x (A i u) * Expr.eval x (D u j) := by
  simp only [entryProduct,Expr.eval_sum,Expr.eval]

theorem safe_entryProduct (x : X → ℝ) (A D : α → α → Expr X) (i j : α)
    (ha : ∀ i j, Expr.safe x (A i j)) (hd : ∀ i j, Expr.safe x (D i j)) :
    Expr.safe x (entryProduct A D i j) := by
  rw [entryProduct,Expr.safe_sum]
  exact fun u => ⟨ha i u,hd u j⟩

theorem cost_entryProduct (A D : α → α → Expr X) (hB : 10 ≤ B)
    (hα : Fintype.card α ≤ B) (ha : ∀ i j, Expr.cost (A i j) ≤ B)
    (hd : ∀ i j, Expr.cost (D i j) ≤ 6*B+1) (i j : α) :
    Expr.cost (entryProduct A D i j) ≤ B^3 := by
  refine (Expr.cost_sum (B := 7*B+2) (fun u => .mul (A i u) (D u j)) ?_).trans ?_
  · intro u
    rw [Expr.cost]
    have := ha i u
    have := hd u j
    omega
  · calc
      _ ≤ 1+B*(7*B+2+1) := Nat.add_le_add_left (Nat.mul_le_mul_right _ hα) _
      _ ≤ B*(7*B+4) := by nlinarith
      _ ≤ B*(B^2) := Nat.mul_le_mul_left _ (by nlinarith)
      _ = B^3 := by ring

end Product

variable [DecidableEq κ]

def diagExpr (κ : Type) [DecidableEq κ] (H : ι → ι → Expr X) :
    ι ⊕ κ → ι ⊕ κ → Expr X
  | .inl i, .inl j => H i j
  | .inr i, .inr j => if i = j then .one else .nat 0
  | _,_ => .nat 0

theorem eval_diagExpr (x : X → ℝ) (H : ι → ι → Expr X) (i j : ι ⊕ κ) :
    Expr.eval x (diagExpr κ H i j) =
      diagH κ (Matrix.of fun i j => Expr.eval x (H i j)) i j := by
  cases i <;> cases j <;> simp [diagExpr,diagH,Matrix.one_apply,apply_ite,Expr.eval]

theorem safe_diagExpr (x : X → ℝ) (H : ι → ι → Expr X) (i j : ι ⊕ κ)
    (hH : ∀ i j, Expr.safe x (H i j)) : Expr.safe x (diagExpr κ H i j) := by
  cases i <;> cases j <;> simp [diagExpr,apply_ite,Expr.safe,hH]

theorem cost_diagExpr (H : ι → ι → Expr X) (hB : 10 ≤ B) (hH : ∀ i j, Expr.cost (H i j) ≤ B)
    (i j : ι ⊕ κ) : Expr.cost (diagExpr κ H i j) ≤ B := by
  cases i <;> cases j <;> simp [diagExpr,apply_ite,Expr.cost,hH] <;> omega

end GraphClustering.Cycle.Compute
