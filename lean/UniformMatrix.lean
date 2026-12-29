module

public import UniformMatrixShift

/-! Entries of the covariance-times-quadratic-form matrix in the denominator table. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
namespace GraphClustering.Cycle.Compute
open GraphClustering.Uniform Matrix

variable {X ι κ : Type} [DecidableEq κ] {B k : ℕ}

def pairCovExpr (κ : Type) [DecidableEq κ] (H : ι → ι → Expr X)
    (i j : PairSpace ι κ) : Expr X :=
  if i.1 = j.1 then diagExpr κ H i.2 j.2 else .nat 0

theorem eval_pairCovExpr [Fintype κ] (x : X → ℝ) (H : ι → ι → Expr X) (i j : PairSpace ι κ) :
    Expr.eval x (pairCovExpr κ H i j) =
      pairCov κ (Matrix.of fun i j => Expr.eval x (H i j)) i j := by
  by_cases h : i.1 = j.1 <;> simp [pairCovExpr,h,Expr.eval,eval_diagExpr,diagH,pairCov,pairCopies]

theorem safe_pairCovExpr (x : X → ℝ) (H : ι → ι → Expr X) (i j : PairSpace ι κ)
    (hH : ∀ i j, Expr.safe x (H i j)) : Expr.safe x (pairCovExpr κ H i j) := by
  unfold pairCovExpr
  split
  · exact safe_diagExpr x H i.2 j.2 hH
  · trivial

theorem cost_pairCovExpr (H : ι → ι → Expr X) (hB : 10 ≤ B)
    (hH : ∀ i j, Expr.cost (H i j) ≤ B) (i j : PairSpace ι κ) :
    Expr.cost (pairCovExpr κ H i j) ≤ B := by
  unfold pairCovExpr
  split
  · exact cost_diagExpr H hB hH i.2 j.2
  · rw [Expr.cost]; omega

variable [DecidableEq ι]

/-- The two Gram terms in a diagonal block carry their two ordered node charges.
The off-diagonal blocks use the same feature entry in the two orientations. -/
def pairQExpr (y : ι × κ → Expr X) (z : Feature → Fin (k+1)) :
    PairSpace ι κ → PairSpace ι κ → Expr X
  | (a,.inl i), (b,.inl j) =>
    if i = j then .add (.nat (z (some (false,a,b))).val) (.nat (z (some (false,b,a))).val)
    else .nat 0
  | (a,.inr i), (b,.inr j) =>
    if i = j then .add (.nat (z (some (true,a,b))).val) (.nat (z (some (true,b,a))).val)
    else .nat 0
  | (a,.inl i), (b,.inr j) => if a = b then .mul (.nat (z none).val) (y (i,j)) else .nat 0
  | (a,.inr j), (b,.inl i) => if a = b then .mul (.nat (z none).val) (y (i,j)) else .nat 0

theorem eval_pairQExpr (x : X → ℝ) (y : ι × κ → Expr X)
    (z : Feature → Fin (k+1)) (i j : PairSpace ι κ) :
    Expr.eval x (pairQExpr y z i j) =
      pairQ (noiseMatrix (fun e => Expr.eval x (y e))) (node z) i j := by
  rcases i with ⟨a,i|i⟩ <;> rcases j with ⟨b,j|j⟩ <;> by_cases h : a = b <;>
    simp [pairQExpr,pairQ,pairSubQ,h,Matrix.one_apply,node,noiseMatrix,Expr.eval,apply_ite] <;>
    split <;> simp_all

theorem safe_pairQExpr (x : X → ℝ) (y : ι × κ → Expr X)
    (z : Feature → Fin (k+1)) (i j : PairSpace ι κ)
    (hy : ∀ e, Expr.safe x (y e)) : Expr.safe x (pairQExpr y z i j) := by
  rcases i with ⟨a,i|i⟩ <;> rcases j with ⟨b,j|j⟩ <;>
    simp [pairQExpr,apply_ite,Expr.safe,hy]

theorem cost_pairQExpr (y : ι × κ → Expr X) (hy : ∀ e, Expr.cost (y e) ≤ 5*B)
    (hk : k+1 ≤ B) (z : Feature → Fin (k+1)) (i j : PairSpace ι κ) :
    Expr.cost (pairQExpr y z i j) ≤ 6*B+1 := by
  have hv (e : ι × κ) : (z none).val+1 + Expr.cost (y e) + 1 ≤ 6*B+1 := by
    have := hy e
    omega
  rcases i with ⟨a,i|i⟩ <;> rcases j with ⟨b,j|j⟩ <;>
    simp only [pairQExpr] <;> split <;> simp only [Expr.cost] <;>
    first | exact hv _ | omega

variable [Fintype ι] [Fintype κ] [Ordered ι] [Ordered κ]

def pairExpr (H : ι → ι → Expr X) (y : ι × κ → Expr X)
    (z : Feature → Fin (k+1)) (i j : PairSpace ι κ) : Expr X :=
  entryProduct (pairCovExpr κ H) (pairQExpr y z) i j

theorem eval_pairExpr (x : X → ℝ) (H : ι → ι → Expr X) (y : ι × κ → Expr X)
    (z : Feature → Fin (k+1)) (i j : PairSpace ι κ) :
    Expr.eval x (pairExpr H y z i j) =
      (pairCov κ (Matrix.of fun i j => Expr.eval x (H i j)) *
        pairQ (noiseMatrix (fun e => Expr.eval x (y e))) (node z)) i j := by
  simp only [pairExpr,eval_entryProduct,eval_pairCovExpr,eval_pairQExpr,Matrix.mul_apply]

theorem safe_pairExpr (x : X → ℝ) (H : ι → ι → Expr X) (y : ι × κ → Expr X)
    (z : Feature → Fin (k+1)) (i j : PairSpace ι κ)
    (hH : ∀ i j, Expr.safe x (H i j)) (hy : ∀ e, Expr.safe x (y e)) :
    Expr.safe x (pairExpr H y z i j) :=
  safe_entryProduct x _ _ i j (fun i j => safe_pairCovExpr x H i j hH)
    (fun i j => safe_pairQExpr x y z i j hy)

theorem cost_pairExpr (H : ι → ι → Expr X) (y : ι × κ → Expr X)
    (hB : 10 ≤ B) (hα : 2*(Fintype.card ι + Fintype.card κ) ≤ B)
    (hH : ∀ i j, Expr.cost (H i j) ≤ B) (hy : ∀ e, Expr.cost (y e) ≤ 5*B)
    (hk : k+1 ≤ B) (z : Feature → Fin (k+1)) (i j : PairSpace ι κ) :
    Expr.cost (pairExpr H y z i j) ≤ B^3 :=
  cost_entryProduct _ _ hB (by simpa [PairSpace] using hα)
    (cost_pairCovExpr H hB hH) (cost_pairQExpr y hy hk z) i j

end GraphClustering.Cycle.Compute
