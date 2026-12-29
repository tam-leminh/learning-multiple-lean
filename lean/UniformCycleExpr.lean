module

public import UniformCycleFeatures
public import UniformRidgeExpr

/-! Expression programs for the coefficient recurrence. Four temporary rows implement the four products of Gram entries. -/

@[expose] public section
section
open Filter MeasureTheory Real
open scoped ENNReal Topology Classical
namespace GraphClustering.Cycle.Compute

open Finset Matrix GraphClustering.Uniform

namespace FeatureProgram

abbrev Index (k : ℕ) := Feature → Fin (k+1)
abbrev Temp (k : ℕ) := Option (Bool × Bool) × Index (k+1)

variable {k B : ℕ}


def first (z : Index 1) : Expr Empty :=
  advanceExpr (k := 0) (fun _ => .one) none z

def shift (k : ℕ) (a b : Bool) (z : Index (k+1)) : Expr (Index k) :=
  advanceExpr (k := k) Expr.var (some (true,a,b)) z

def fromTemp (k : ℕ) (p : Option (Bool × Bool)) (i : Feature) (z : Index (k+2)) :
    Expr (Temp k) :=
  advanceExpr (k := k+1) (fun j => Expr.var (p,j)) i z

def next (k : ℕ) (z : Index (k+2)) : Expr (Temp k) :=
  .div (.sub (fromTemp k none none z)
    (Expr.sumList (fun a => Expr.sumList (fun b =>
      fromTemp k (some (a,b)) (some (false,a,b)) z) [true,false]) [true,false]))
    (.nat (k+2))

noncomputable def temp (u : FeatureRow k) (v : FeatureRow (k+1)) : Temp k → ℝ
  | (none,i) => v i
  | (some (a,b),i) => Expr.eval u (shift k a b i)

noncomputable def tables : (k : ℕ) → FeatureRow k × FeatureRow (k+1)
  | 0 => (fun _ => Expr.eval Empty.elim (.one),fun z => Expr.eval Empty.elim (first z))
  | k+1 =>
    let t := tables k
    let x := temp t.1 t.2
    (t.2, fun z => Expr.eval x (next k z))

theorem eval_first (z : Index 1) :
    Expr.eval Empty.elim (first z) = advance (k := 0) (fun _ => 1) none z := by
  rw [first,eval_advanceExpr]
  rfl

theorem eval_shift (u : FeatureRow k) (a b : Bool) (z : Index (k+1)) :
    Expr.eval u (shift k a b z) = advance u (some (true,a,b)) z := by
  rw [shift,eval_advanceExpr]
  rfl

theorem eval_fromTemp (x : Temp k → ℝ) (p : Option (Bool × Bool)) (i : Feature)
    (z : Index (k+2)) :
    Expr.eval x (fromTemp k p i z) = advance (fun j => x (p,j)) i z := by
  rw [fromTemp,eval_advanceExpr]
  rfl

theorem eval_next (u : FeatureRow k) (v : FeatureRow (k+1)) (z : Index (k+2)) :
    Expr.eval (temp u v) (next k z) = nextFeature u v z := by
  simp only [next,Expr.eval,Expr.eval_sumList,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,add_zero,eval_fromTemp,temp,eval_shift,Nat.cast_add,Nat.cast_ofNat,
    nextFeature,advanceSq,Fintype.sum_bool]

theorem tables_eq (k : ℕ) : tables k = featureRows k := by
  induction k with
  | zero =>
    simp only [tables,featureRows,eval_first,Expr.eval]
  | succ k ih =>
    simp only [tables,featureRows,ih,eval_next]

theorem safe_first (z : Index 1) : Expr.safe Empty.elim (first z) :=
  safe_advanceExpr _ _ _ _ (fun _ => trivial)

theorem safe_shift (u : FeatureRow k) (a b : Bool) (z : Index (k+1)) :
    Expr.safe u (shift k a b z) :=
  safe_advanceExpr _ _ _ _ (fun _ => trivial)

theorem safe_fromTemp (x : Temp k → ℝ) (p : Option (Bool × Bool)) (i : Feature)
    (z : Index (k+2)) : Expr.safe x (fromTemp k p i z) :=
  safe_advanceExpr _ _ _ _ (fun _ => trivial)

theorem safe_next (x : Temp k → ℝ) (z : Index (k+2)) : Expr.safe x (next k z) := by
  simp only [next,Expr.safe,Expr.safe_sumList,safe_fromTemp,Expr.eval]
  simp
  positivity

end FeatureProgram

end GraphClustering.Cycle.Compute
end
