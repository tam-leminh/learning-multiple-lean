module

public import UniformExpr
public import CycleComputeCosts

/-! Explicit arithmetic instructions for the matrix products and the
coefficient recurrence. The input registers of each stage refer only to
the matrices and coefficients computed in previous stages. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
namespace GraphClustering.Uniform.Trace

open Finset Matrix

abbrev ProductSlot (I : Type) := Bool × I × I
abbrev Slot (I : Type) (k : ℕ) := (Fin (k+1) × I × I) ⊕ Fin (k+1)

variable {I : Type} [Fintype I] [Ordered I]

/-- The two input matrices occupy the two blocks of product registers. -/
def matrixExpr (u v : I) : Expr (ProductSlot I) :=
  Expr.sum (fun j : I => .mul (.var (false,u,j)) (.var (true,j,v)))

def diagExpr (I : Type) [Fintype I] [Ordered I] {k : ℕ} (i : Fin (k+1)) :
    Expr (Slot I k) :=
  Expr.sum (fun u : I => .var (.inl (i,u,u)))

def multiplier {ι : Type} (half : Bool) : Expr ι :=
  if half then .div .one (.nat 2) else .sub (.nat 0) .one

/-- Compute coefficient k+1 from powers 1 through k+1 and coefficients
0 through k. The two multipliers are 1/2 for the moment series and -1 for
the determinant series. -/
def scalarExpr (I : Type) [Fintype I] [Ordered I] (half : Bool) (k : ℕ) :
    Expr (Slot I k) :=
  .mul (.div (multiplier half) (.nat (k+1)))
    (Expr.sum (fun i : Fin (k+1) => .mul (diagExpr I i)
      (.var (.inr ⟨k-i.val, by omega⟩))))

theorem safe_matrixExpr (x : ProductSlot I → ℝ) (u v : I) :
    (matrixExpr u v).safe x := by
  simp [matrixExpr, Expr.safe]

theorem safe_diagExpr {k : ℕ} (x : Slot I k → ℝ) (i : Fin (k+1)) :
    (diagExpr I i).safe x := by
  simp [diagExpr, Expr.safe]

theorem safe_multiplier {ι : Type} (x : ι → ℝ) (half : Bool) :
    (multiplier half).safe x := by
  cases half <;> norm_num [multiplier, Expr.safe, Expr.eval]

theorem safe_scalarExpr (half : Bool) (k : ℕ) (x : Slot I k → ℝ) :
    (scalarExpr I half k).safe x := by
  simp only [scalarExpr, Expr.safe, safe_multiplier, Expr.eval, Expr.safe_sum, safe_diagExpr]
  simp
  positivity

theorem cost_matrixExpr (u v : I) : (matrixExpr u v).cost ≤ 4 * Fintype.card I + 1 := by
  refine (Expr.cost_sum (B := 3) (fun j : I =>
    (.mul (.var (false,u,j)) (.var (true,j,v)) : Expr (ProductSlot I))) (fun _ => le_rfl)).trans ?_
  omega

theorem cost_diagExpr (I : Type) [Fintype I] [Ordered I] {k : ℕ} (i : Fin (k+1)) :
    (diagExpr I i).cost ≤ 1 + Fintype.card I * 2 :=
  Expr.cost_sum (B := 1) _ (fun _ => le_rfl)

theorem cost_scalarExpr (I : Type) [Fintype I] [Ordered I] (half : Bool) (k : ℕ) :
    (scalarExpr I half k).cost ≤ (k+1)*(2*Fintype.card I+4) + k + 10 := by
  have hm : (multiplier half : Expr (Slot I k)).cost ≤ 5 := by
    cases half <;> norm_num [multiplier, Expr.cost]
  have h := Expr.cost_sum (B := 2*Fintype.card I+3) (fun i : Fin (k+1) =>
    (.mul (diagExpr I i) (.var (.inr ⟨k-i.val, by omega⟩)) : Expr (Slot I k)))
    (fun i => by rw [Expr.cost, Expr.cost]; have := cost_diagExpr I i; omega)
  rw [Fintype.card_fin, show 2*Fintype.card I+3+1 = 2*Fintype.card I+4 by omega] at h
  rw [scalarExpr, Expr.cost, Expr.cost, Expr.cost]
  omega

noncomputable section

def input (A B : Matrix I I ℝ) : ProductSlot I → ℝ
  | (false,i,j) => A i j
  | (true,i,j) => B i j

def product (A B : Matrix I I ℝ) : Matrix I I ℝ :=
  Matrix.of (fun i j => (matrixExpr i j).eval (input A B))

theorem product_eq (A B : Matrix I I ℝ) : product A B = A * B := by
  ext i j
  simp only [product, Matrix.of_apply, matrixExpr, Expr.eval_sum, Expr.eval, input,
    Matrix.mul_apply]

/-- At order k, retain k+1 matrices and k+1 coefficients. -/
structure Table (I : Type) (k : ℕ) where
  powers : Fin (k+1) → Matrix I I ℝ
  coeff : Fin (k+1) → ℝ

def read {k : ℕ} (t : Table I k) : Slot I k → ℝ
  | .inl (i,u,v) => t.powers i u v
  | .inr i => t.coeff i

def scale (half : Bool) : ℝ := if half then 2⁻¹ else -1

theorem eval_multiplier {ι : Type} (x : ι → ℝ) (half : Bool) :
    (multiplier half).eval x = scale half := by
  cases half <;> norm_num [multiplier, Expr.eval, scale]

theorem eval_diagExpr {k : ℕ} (t : Table I k) (i : Fin (k+1)) :
    (diagExpr I i).eval (read t) = (t.powers i).trace := by
  rw [diagExpr, Expr.eval_sum]
  rfl

theorem eval_scalarExpr (half : Bool) {k : ℕ} (t : Table I k) :
    (scalarExpr I half k).eval (read t) = (scale half / (k+1:ℝ)) *
      ∑ i : Fin (k+1), (t.powers i).trace * t.coeff ⟨k-i.val, by omega⟩ := by
  simp only [scalarExpr, Expr.eval, eval_multiplier, Expr.eval_sum, eval_diagExpr,
    read, Nat.cast_add, Nat.cast_one]

/-- A single iteration appends one row to each table. -/
def tables (half : Bool) (A : Matrix I I ℝ) : (k : ℕ) → Table I k
  | 0 => ⟨fun _ => A, fun _ => Expr.eval Empty.elim .one⟩
  | k+1 =>
    let t := tables half A k
    ⟨Fin.snoc t.powers (product (t.powers (Fin.last k)) A),
      Fin.snoc t.coeff ((scalarExpr I half k).eval (read t))⟩

def run (half : Bool) (A : Matrix I I ℝ) (k : ℕ) : ℝ :=
  (tables half A k).coeff (Fin.last k)

end
end GraphClustering.Uniform.Trace
