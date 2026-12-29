module

public import TrialBase
public import TrialScale
public import UniformDyadicBase

/-! Evaluate the first admissible dyadic scale by checking consecutive
exponents from zero to n-1. The default scale has exponent n. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
namespace GraphClustering.Uniform.Threshold

open Finset GraphClustering.NetEval GraphClustering.TrialSearch
open GraphClustering.UniformDyadic (natExpr natExpr_eval natExpr_ops natExpr_safe
  power_eval power_ops power_safe)

inductive Input where
  | logTwo
  | constant
  | fraction
  | signal

noncomputable def design (t : Params) (c₂ : ℝ) : Input → ℝ
  | .logTwo => Real.log 2
  | .constant => c₂
  | .fraction => t.β
  | .signal => t.b

def budgetExpr (n : ℕ) : Expr Input :=
  .mul (UniformDyadic.power (.div (.var .constant) (natExpr 2)) 3)
    (.mul (.var .logTwo) (natExpr (Nat.log 2 n)))

def gapExpr (k : ℕ) : Expr Input :=
  .div .one (UniformDyadic.power (natExpr 2) k)

def scaleFrom (n : ℕ) : ℕ → ℕ → Expr Input
  | 0, k => gapExpr k
  | m+1, k =>
    .branch (.mul (natExpr n) (UniformDyadic.power (gapExpr k) 3)) (budgetExpr n)
      (gapExpr k) (scaleFrom n m (k+1))

def scale (n : ℕ) : Expr Input := scaleFrom n n 0

theorem budget_eval (t : Params) (c₂ : ℝ) (n : ℕ) :
    (budgetExpr n).eval (design t c₂) = budget c₂ n := by
  simp only [budgetExpr,Expr.eval,power_eval,natExpr_eval,Nat.cast_ofNat,design,budget]

theorem gap_eval (x : Input → ℝ) (k : ℕ) :
    (gapExpr k).eval x = Replicate.spacing k := by
  simp only [gapExpr,Expr.eval,power_eval,natExpr_eval,Nat.cast_ofNat,one_div,Replicate.spacing]

theorem scaleFrom_eval (t : Params) (c₂ : ℝ) (n m k : ℕ)
    (hk : k ≤ power c₂ n) (h : k+m = n) :
    (scaleFrom n m k).eval (design t c₂) = dyadic c₂ n := by
  induction m generalizing k with
  | zero =>
    have he : k = power c₂ n := by have := power_le c₂ n; omega
    rw [scaleFrom,gap_eval,he,dyadic]
  | succ m ih =>
    rw [scaleFrom, Expr.eval, Expr.eval, power_eval, gap_eval, natExpr_eval, budget_eval]
    split
    next hy =>
      have hm : k ∈ exponents c₂ n :=
        mem_insert_of_mem (mem_filter.mpr ⟨mem_range.mpr (by omega), hy⟩)
      have he := le_antisymm hk (min'_le _ _ hm)
      rw [he,dyadic]
    next hy =>
      have hm : k ∉ exponents c₂ n := by
        intro ha
        rcases mem_insert.mp ha with h'|h'
        · omega
        · exact hy (mem_filter.mp h').2
      have he : k ≠ power c₂ n := fun eq => hm (eq.symm ▸ min'_mem _ (exponents_nonempty c₂ n))
      exact ih _ (by omega) (by omega)

theorem scale_eval (t : Params) (c₂ : ℝ) (n : ℕ) :
    (scale n).eval (design t c₂) = dyadic c₂ n :=
  scaleFrom_eval t c₂ n n 0 (Nat.zero_le _) (Nat.zero_add _)

theorem budget_safe (x : Input → ℝ) (n : ℕ) : (budgetExpr n).safe x :=
  ⟨power_safe (x := x) (t := .div (.var Input.constant) (natExpr 2))
    ⟨trivial,natExpr_safe _ _,by rw [natExpr_eval]; norm_num⟩ _, trivial,natExpr_safe _ _⟩

theorem gap_safe (x : Input → ℝ) (k : ℕ) : (gapExpr k).safe x :=
  ⟨trivial,power_safe (natExpr_safe _ _) _,by rw [power_eval,natExpr_eval]; positivity⟩

theorem scaleFrom_safe (x : Input → ℝ) (n m k : ℕ) : (scaleFrom n m k).safe x := by
  induction m generalizing k with
  | zero => exact gap_safe _ _
  | succ m ih =>
    exact ⟨⟨natExpr_safe _ _,power_safe (gap_safe _ _) _⟩,budget_safe _ _,gap_safe _ _,ih _⟩

theorem scale_safe (x : Input → ℝ) (n : ℕ) : (scale n).safe x := scaleFrom_safe _ _ _ _

theorem gap_ops (k : ℕ) : (gapExpr k).ops = 6*k+3 := by
  simp only [gapExpr,Expr.ops,power_ops,natExpr_ops]
  ring

theorem budget_ops (n : ℕ) : (budgetExpr n).ops = 2*Nat.log 2 n + 29 := by
  simp only [budgetExpr,Expr.ops,power_ops,natExpr_ops]
  ring

theorem scaleFrom_ops (n m k : ℕ) (h : k+m = n) :
    (scaleFrom n m k).ops ≤ 6*n+3 + m*(28*n+48) := by
  induction m generalizing k with
  | zero => rw [scaleFrom,gap_ops]; omega
  | succ m ih =>
    have hh := ih (k+1) (by omega)
    have hl : Nat.log 2 n ≤ n := Nat.log_le_self _ _
    rw [scaleFrom,Expr.ops,Expr.ops,power_ops,gap_ops,natExpr_ops,budget_ops,Nat.succ_mul m (28*n+48)]
    omega

theorem scale_ops (n : ℕ) : (scale n).ops ≤ 64*(n+1)^2 := by
  refine (scaleFrom_ops n n 0 (Nat.zero_add _)).trans ?_
  nlinarith

end GraphClustering.Uniform.Threshold
