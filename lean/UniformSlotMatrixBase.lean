module

public import UniformScore
public import UniformTrace
public import UniformMatrix

/-! Initial matrices for the two trace recurrences. The input registers hold
the entries of H and y. Each offset is an integer literal in the expression. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
namespace GraphClustering.Uniform.Score
open GraphClustering.Cycle GraphClustering.Cycle.Compute Finset

abbrev MatrixInput (ι κ : Type) := (ι × ι) ⊕ (ι × κ)

variable {ι κ X I : Type} {B n : ℕ}

def matrixInput (H : Matrix ι ι ℝ) (y : ι × κ → ℝ) : MatrixInput ι κ → ℝ
  | .inl (i,j) => H i j
  | .inr e => y e

def matrixVar (κ : Type) (i j : ι) : Expr (MatrixInput ι κ) := .var (.inl (i,j))

def offsetVar (t : ι × κ → ℕ) (e : ι × κ) : Expr (MatrixInput ι κ) :=
  .add (.var (.inr e)) (.nat (t e))

theorem cost_offsetVar (hB : 10 ≤ B) (t : ι × κ → ℕ) (ht : ∀ e, t e ≤ 4*B)
    (e : ι × κ) : Expr.cost (offsetVar t e) ≤ 5*B := by
  simp only [offsetVar,Expr.cost]
  have := ht e
  omega

section Program

variable [Fintype I] [Ordered I]

noncomputable def matrixRun (x : X → ℝ) (A : I → I → Expr X) (half : Bool) (n : ℕ) :=
  Trace.run half (Matrix.of fun i j => Expr.eval x (A i j)) n

/-- Safety of the actual inputs at initialization and each subsequent update. -/
def matrixSafe (x : X → ℝ) (A : I → I → Expr X) (half : Bool) (n : ℕ) : Prop :=
  (∀ i j, Expr.safe x (A i j)) ∧ Expr.safe Empty.elim .one ∧
  ∀ k < n,
    let M := Matrix.of fun i j => Expr.eval x (A i j)
    let u := Trace.tables half M k
    (∀ i j, Expr.safe (Trace.input (u.powers (Fin.last k)) M) (Trace.matrixExpr i j)) ∧
      Expr.safe (Trace.read u) (Trace.scalarExpr I half k)

theorem matrix_safe (x : X → ℝ) (A : I → I → Expr X) (half : Bool) (n : ℕ)
    (ha : ∀ i j, Expr.safe x (A i j)) : matrixSafe x A half n :=
  ⟨ha,trivial,fun k _ => ⟨Trace.safe_matrixExpr _,Trace.safe_scalarExpr half k _⟩⟩

/-- Both initial matrices already include their product. The trace program
itself therefore starts by writing the initial coefficient one. -/
def matrixWork (A : I → I → Expr X) (half : Bool) (n : ℕ) :=
  (∑ i, ∑ j, Expr.cost (A i j)) + ((Expr.one : Expr Empty).cost +
    ∑ k ∈ range n, (Trace.productWork I + (Trace.scalarExpr I half k).cost))

theorem matrix_work (hB : 10 ≤ B) (hd : Fintype.card I ≤ B)
    (A : I → I → Expr X) (half : Bool) (hn : n+1 ≤ B)
    (ha : ∀ i j, Expr.cost (A i j) ≤ B^3) : matrixWork A half n ≤ B^8 := by
  have h₁ : (∑ i, ∑ j, Expr.cost (A i j)) ≤ B^5 := by
    refine (sum_le_sum fun i _ => sum_le_sum fun j _ => ha i j).trans ?_
    simp only [sum_const,card_univ,smul_eq_mul]
    exact (Nat.mul_le_mul hd (Nat.mul_le_mul_right _ hd)).trans_eq (by ring)
  have h₂ := (Trace.work_le I half n).trans (Trace.bound_le hB hd (by omega))
  have h₃ : B^5 ≤ B^6 := Nat.pow_le_pow_right (by omega) (by decide)
  have h₄ : B^6+B^6 ≤ B^8 := by
    rw [← two_mul,show B^8 = B^2 * B^6 by ring]
    exact Nat.mul_le_mul_right _ (by nlinarith)
  unfold Trace.work at h₂
  unfold matrixWork
  omega

end Program

end GraphClustering.Uniform.Score
