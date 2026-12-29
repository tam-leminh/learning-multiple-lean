module

public import UniformDyadicGraph

/-! For the known-parameter variant the fixed design contains each weight,
rate and exponential of the negative rate. The expression generator only
takes integer indices. -/

@[expose] public section
namespace GraphClustering.UniformWalk.Known

open NetEval Degree
open UniformDyadic (natExpr natExpr_eval natExpr_ops natExpr_safe
  sumExpr sumExpr_eval sumExpr_ops sumExpr_safe power power_eval power_safe power_ops
  fac fac_ops fac_eval fac_safe GraphSlot degreeExpr incident)
variable {ℓ n k : ℕ} {δ R : ℝ} {η : Param ℓ}

inductive Slot (ℓ : ℕ) where
  | wt (i : Fin ℓ)
  | rate (i : Fin ℓ)
  | base (i : Fin ℓ)
  | count
  deriving DecidableEq

def input (η : Param ℓ) (r : Fin ℓ → ℝ) (y : ℝ) : Slot ℓ → ℝ
  | .wt i => η.1 i
  | .rate i => η.2 i
  | .base i => r i
  | .count => y

noncomputable def fixed (η : Param ℓ) (i : Fin ℓ) := Real.exp (-η.2 i)

def weight (k : ℕ) (i : Fin ℓ) : Expr (Slot ℓ) :=
  .mul (.var (.wt i)) (.div (.mul (.var (.base i))
    (power (.var (.rate i)) k)) (fac k))

def row (k : ℕ) (i : Fin ℓ) : Expr (Slot ℓ) :=
  .div (weight k i) (sumExpr ℓ (weight k))

def select (i : Fin ℓ) : ℕ → Expr (Slot ℓ)
  | 0 => .zero
  | j+1 => .branch (natExpr j) (.var .count) (row j i) (select i j)

theorem weight_eval (η : Param ℓ) (y : ℝ) (k : ℕ) (i : Fin ℓ) :
    (weight k i).eval (input η (fixed η) y) = η.1 i * phi (η.2 i) k := by
  simp only [weight,Expr.eval,power_eval,fac_eval]
  rfl

theorem row_eval (η : Param ℓ) (y : ℝ) (k : ℕ) (i : Fin ℓ) :
    (row k i).eval (input η (fixed η) y) = posterior η k i := by
  simp only [row,Expr.eval,sumExpr_eval,weight_eval]
  rfl

theorem select_eval (η : Param ℓ) {m : ℕ} (hk : k < m) (i : Fin ℓ) :
    (select i m).eval (input η (fixed η) k) = posterior η k i := by
  induction m with
  | zero => omega
  | succ j ih =>
    have ht : (Expr.var .count).eval (input η (fixed η) k) = (k : ℝ) := rfl
    rw [select, Expr.eval, natExpr_eval, ht]
    simp only [Nat.cast_le]
    split
    · obtain rfl : j = k := by omega
      exact row_eval η _ _ _
    · exact ih (by omega)

theorem weight_safe (x : Slot ℓ → ℝ) (k : ℕ) (i : Fin ℓ) :
    (weight k i).safe x := by
  refine ⟨trivial, ⟨trivial, power_safe (t := .var (Slot.rate i)) trivial k⟩,fac_safe _ _,?_⟩
  rw [fac_eval]
  exact_mod_cast Nat.factorial_pos k

theorem select_safe [NeZero ℓ] (hδ : 0 < δ) (hη : InBox δ R η)
    (y : ℝ) (m : ℕ) (i : Fin ℓ) :
    (select i m).safe (input η (fixed η) y) := by
  induction m with
  | zero => trivial
  | succ j ih =>
    refine ⟨natExpr_safe _ _,trivial,
      ⟨weight_safe _ _ _,sumExpr_safe (weight_safe _ _),?_⟩,ih⟩
    simp only [sumExpr_eval,weight_eval]
    exact mass_pos hδ hη j

theorem weight_cost (k : ℕ) (i : Fin ℓ) : (weight k i).ops = k*(k+5)+7 := by
  simp only [weight,Expr.ops,power_ops,fac_ops]
  ring

def rowBound (ℓ k : ℕ) := (ℓ+1)*(k*(k+5)+8)+1

theorem row_cost (k : ℕ) (i : Fin ℓ) : (row k i).ops ≤ rowBound ℓ k := by
  have h := sumExpr_ops (fun j : Fin ℓ => (weight_cost k j).le)
  rw [Nat.add_assoc _ 7 1, show (7 : ℕ) + 1 = 8 from rfl] at h
  rw [row, Expr.ops,weight_cost,rowBound,Nat.succ_mul]
  omega

def step (ℓ n : ℕ) := 2*n^2+1+1 + rowBound ℓ (n^2) + 1

theorem select_cost (i : Fin ℓ) {m : ℕ} (hm : m ≤ n^2+1) :
    (select i m).ops ≤ m * step ℓ n + 1 := by
  induction m with
  | zero => simp [select, Expr.ops]
  | succ j ih =>
    rw [select, Expr.ops, natExpr_ops, Expr.ops, Nat.succ_mul j (step ℓ n)]
    have hr : (row j i).ops ≤ rowBound ℓ (n^2) := by
      refine (row_cost _ _).trans ?_
      have hj : j ≤ n^2 := by omega
      unfold rowBound
      gcongr
    have := ih (by omega)
    unfold step at *
    omega

/-- The unused non-edge inputs of the common degree expression are zero. -/
noncomputable def edges (g : Graph n) : GraphSlot n → ℝ
  | .edge e => if g e then 1 else 0
  | _ => 0

theorem degree_eval (g : Graph n) (v : Fin n) :
    (degreeExpr v).eval (edges g) = (degree g v : ℝ) := by
  rw [degreeExpr, sumExpr_eval, degree, Fintype.sum_prod_type, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [sumExpr_eval, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro b _
  by_cases hi : a = v ∨ b = v <;> simp [incident, hi, Expr.eval, edges, Nat.cast_ite]

theorem degree_lt (g : Graph n) (v : Fin n) : degree g v < n^2+1 := by
  apply Nat.lt_succ_of_le
  calc
    _ ≤ ∑ _ : Edge n, (1 : ℕ) := Finset.sum_le_sum fun _ _ => by split <;> omega
    _ = _ := by simp [Edge, sq]

end GraphClustering.UniformWalk.Known
