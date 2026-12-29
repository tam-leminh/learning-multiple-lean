module

public import TrialGrid
public import UniformDyadicBase

/-! Uniform generation of the trial-grid candidate at a fitted degree law.
The guarded denominator remains positive even inside the unselected arm. -/

@[expose] public section
namespace GraphClustering.UniformTrialCandidate

open Degree CandidateNet NetEval
open UniformDyadic (natExpr natExpr_eval natExpr_safe natExpr_ops
  sumExpr sumExpr_eval sumExpr_safe sumExpr_ops)

variable {ℓ n : ℕ} {δ R : ℝ} {ξ : Param ℓ} {α : Type}

abbrev Source (ℓ : ℕ) := Fin ℓ ⊕ Fin ℓ

noncomputable def input (ξ : Param ℓ) : Source ℓ → ℝ := Sum.elim ξ.1 ξ.2

def digit (n k : ℕ) : Expr α := .div (natExpr k) (natExpr n)

theorem digit_eval (x : α → ℝ) (n k : ℕ) :
    (digit n k).eval x = (k:ℝ) / n := by
  rw [digit,Expr.eval,natExpr_eval,natExpr_eval]

theorem digit_safe (x : α → ℝ) (hn : 0 < n) (k : ℕ) : (digit n k).safe x := by
  rw [digit,Expr.safe,natExpr_eval]
  exact ⟨natExpr_safe _ _,natExpr_safe _ _,by positivity⟩

theorem digit_ops {k : ℕ} (hk : k ≤ 2*n) : (digit n k : Expr α).ops ≤ 6*n+3 := by
  rw [digit,Expr.ops,natExpr_ops,natExpr_ops]
  omega

def guarded (x y : Expr α) : Expr α :=
  .branch y .zero .zero (.div x (.branch y .zero .one y))

theorem guarded_eval (ρ : α → ℝ) (x y : Expr α) (hy : 0 ≤ y.eval ρ) :
    (guarded x y).eval ρ = x.eval ρ / y.eval ρ := by
  rcases hy.eq_or_lt with h|h
  · simp [guarded,Expr.eval,← h]
  · simp [guarded,Expr.eval,not_le.mpr h]

theorem guarded_safe {ρ : α → ℝ} {x y : Expr α} (hx : x.safe ρ) (hy : y.safe ρ) :
    (guarded x y).safe ρ := by
  refine ⟨hy,trivial,trivial,hx,⟨hy,trivial,trivial,hy⟩,?_⟩
  simp only [Expr.eval]
  by_cases h : y.eval ρ ≤ 0
  · simp [h]
  · simpa [h] using lt_of_not_ge h

theorem guarded_ops (x y : Expr α) :
    (guarded x y).ops = x.ops + 3*y.ops + 7 := by
  simp only [guarded,Expr.ops]
  omega

def massExpr (i : Index ℓ n) : Expr (Source ℓ) :=
  sumExpr ℓ (fun j => .mul (.var (.inl j)) (digit n (i.1 j).val))

def tauExpr (i : Index ℓ n) : Expr (Source ℓ) :=
  let t := digit n i.2.2.2.val
  if i.2.2.1 then t else .sub .zero t

def expr (i : Index ℓ n) : Slot ℓ → Expr (Source ℓ)
  | .weight j => .var (.inl j)
  | .rate j => .var (.inr j)
  | .q j => guarded (digit n (i.1 j).val) (massExpr i)
  | .r j => guarded (digit n (i.2.1 j).val) (.sqrt (massExpr i))
  | .interaction => tauExpr i

theorem massExpr_eval (ξ : Param ℓ) (i : Index ℓ n) :
    (massExpr i).eval (input ξ) = massQ ξ (TrialSearch.raw i) := by
  simp only [massExpr,sumExpr_eval,Expr.eval,digit_eval,massQ,TrialSearch.raw,grid,input,
    Sum.elim_inl]

theorem massExpr_nonneg (hδ : 0 < δ) (hξ : InBox δ R ξ) (i : Index ℓ n) :
    0 ≤ (massExpr i).eval (input ξ) := by
  rw [massExpr_eval]
  exact Finset.sum_nonneg fun j _ =>
    mul_nonneg (hδ.le.trans (hξ.weight j)) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

theorem massExpr_safe (ξ : Param ℓ) (hn : 0 < n) (i : Index ℓ n) :
    (massExpr i).safe (input ξ) :=
  sumExpr_safe fun j => ⟨trivial,digit_safe _ hn (i.1 j).val⟩

theorem massExpr_ops (i : Index ℓ n) : (massExpr i).ops ≤ ℓ*(6*n+6)+1 := by
  apply sumExpr_ops (a := 6*n+5)
  intro j
  rw [Expr.ops,Expr.ops]
  have h := digit_ops (α := Source ℓ) (Nat.le_of_lt_succ (i.1 j).isLt)
  omega

theorem expr_eval (hδ : 0 < δ) (hξ : InBox δ R ξ) (i : Index ℓ n) (a : Slot ℓ) :
    (expr i a).eval (input ξ) = NetEval.input (ξ, TrialSearch.candidate ξ i) a := by
  cases a with
  | weight | rate => rfl
  | q j =>
    rw [expr,guarded_eval _ _ _ (massExpr_nonneg hδ hξ i),massExpr_eval,digit_eval]
    rfl
  | r j =>
    have h : 0 ≤ (Expr.sqrt (massExpr i)).eval (input ξ) := Real.sqrt_nonneg _
    rw [expr,guarded_eval _ _ _ h,Expr.eval,massExpr_eval,digit_eval]
    rfl
  | interaction =>
    cases h : i.2.2.1 <;>
      simp [expr,tauExpr,h,digit_eval,Expr.eval,NetEval.input,TrialSearch.candidate,
        adjust,TrialSearch.raw,grid]

theorem expr_safe (hδ : 0 < δ) (hξ : InBox δ R ξ) (hn : 0 < n)
    (i : Index ℓ n) (a : Slot ℓ) : (expr i a).safe (input ξ) := by
  cases a with
  | weight | rate => trivial
  | q j => exact guarded_safe (digit_safe _ hn _) (massExpr_safe ξ hn i)
  | r j =>
    exact guarded_safe (digit_safe _ hn _) (y := .sqrt (massExpr i)) ⟨massExpr_safe ξ hn i,massExpr_nonneg hδ hξ i⟩
  | interaction =>
    unfold expr tauExpr
    dsimp only
    split
    · exact digit_safe _ hn _
    · exact ⟨trivial,digit_safe _ hn _⟩

def cost (ℓ n : ℕ) := 3*(ℓ*(6*n+6)+1)+6*n+20

theorem expr_ops (i : Index ℓ n) (a : Slot ℓ) : (expr i a).ops ≤ cost ℓ n := by
  have hm := massExpr_ops i
  unfold cost
  cases a with
  | weight | rate => simp only [expr,Expr.ops]; omega
  | q j =>
    rw [expr,guarded_ops]
    have h := digit_ops (α := Source ℓ) (Nat.le_of_lt_succ (i.1 j).isLt)
    omega
  | r j =>
    rw [expr,guarded_ops,Expr.ops]
    have h := digit_ops (α := Source ℓ) (Nat.le_of_lt_succ (i.2.1 j).isLt)
    omega
  | interaction =>
    have h := digit_ops (α := Source ℓ) (n := n) (k := i.2.2.2.val)
      (by have := i.2.2.2.isLt; omega)
    unfold expr tauExpr
    dsimp only
    split
    · omega
    · rw [Expr.ops,Expr.ops]
      omega

theorem cost_le (ℓ n : ℕ) : cost ℓ n ≤ (18*ℓ+23)*(n+1) := by
  unfold cost
  nlinarith

end GraphClustering.UniformTrialCandidate
