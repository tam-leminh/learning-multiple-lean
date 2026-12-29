module
public import NetEval
public import NetEvalChecked
public import Mathlib.Data.Nat.Log

/-! Arithmetic expressions for a dyadic Poisson grid. Reading one fixed
positive input and taking square roots generates every exponential needed
on the grid. All constructors work directly on the natural size parameters. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
namespace GraphClustering.UniformDyadic

open NetEval
variable {α : Type*} {x : α → ℝ}

def natExpr : ℕ → Expr α
  | 0 => .zero
  | j+1 => .add (natExpr j) .one

def power (t : Expr α) : ℕ → Expr α
  | 0 => .one
  | j+1 => .mul (power t j) t

def roots (t : Expr α) : ℕ → Expr α
  | 0 => t
  | j+1 => .sqrt (roots t j)

def fac : ℕ → Expr α
  | 0 => .one
  | j+1 => .mul (natExpr (j+1)) (fac j)

def sumExpr : (l : ℕ) → (Fin l → Expr α) → Expr α
  | 0, _ => .zero
  | l+1, f => .add (f 0) (sumExpr l (fun i => f i.succ))

theorem natExpr_eval (x : α → ℝ) (j : ℕ) : (natExpr j).eval x = j := by
  induction j <;> simp [natExpr, Expr.eval, *]

theorem natExpr_safe (x : α → ℝ) (j : ℕ) : (natExpr j).safe x := by
  induction j <;> simp [natExpr, Expr.safe, *]

theorem natExpr_ops (j : ℕ) : (natExpr j : Expr α).ops = 2*j + 1 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [natExpr, Expr.ops, ih, Expr.ops]; ring

theorem power_eval (x : α → ℝ) (t : Expr α) (j : ℕ) :
    (power t j).eval x = t.eval x ^ j := by
  induction j <;> simp [power, Expr.eval, pow_succ, *]

theorem power_safe {t : Expr α} (ht : t.safe x) (j : ℕ) :
    (power t j).safe x := by
  induction j <;> simp [power, Expr.safe, *]

theorem power_ops (t : Expr α) (j : ℕ) : (power t j).ops = j * (t.ops+1) + 1 := by
  induction j with
  | zero => simp [power, Expr.ops]
  | succ j ih => rw [power, Expr.ops, ih]; ring

theorem roots_eval {t : Expr α} {u : ℝ} (ht : t.eval x = Real.exp u) (j : ℕ) :
    (roots t j).eval x = Real.exp (u / 2^j) := by
  induction j with
  | zero => simpa [roots] using ht
  | succ j ih => rw [roots, Expr.eval, ih, ← Real.exp_half, div_div, pow_succ]

theorem roots_safe {t : Expr α} {u : ℝ} (hs : t.safe x)
    (ht : t.eval x = Real.exp u) (j : ℕ) : (roots t j).safe x := by
  induction j with
  | zero => exact hs
  | succ j ih =>
    rw [roots, Expr.safe, roots_eval ht j]
    exact ⟨ih, (Real.exp_pos _).le⟩

theorem roots_ops (t : Expr α) (j : ℕ) : (roots t j).ops = t.ops+j := by
  induction j <;> simp [roots, Expr.ops, *, Nat.add_assoc]

theorem fac_eval (x : α → ℝ) (j : ℕ) : (fac j).eval x = j.factorial := by
  induction j with
  | zero => simp [fac, Expr.eval]
  | succ j ih => rw [fac, Expr.eval, natExpr_eval, ih, Nat.factorial_succ, Nat.cast_mul]

theorem fac_safe (x : α → ℝ) (j : ℕ) : (fac j).safe x := by
  induction j <;> simp [fac, Expr.safe, natExpr_safe, *]

theorem fac_ops (j : ℕ) : (fac j : Expr α).ops = j * (j+3) + 1 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [fac, Expr.ops, natExpr_ops, ih]; ring

theorem sumExpr_eval (x : α → ℝ) (l : ℕ) (t : Fin l → Expr α) :
    (sumExpr l t).eval x = ∑ i, (t i).eval x := by
  induction l with
  | zero => simp [sumExpr, Expr.eval]
  | succ l ih => rw [sumExpr, Expr.eval, ih, Fin.sum_univ_succ]

theorem sumExpr_safe {l : ℕ} {t : Fin l → Expr α} (ht : ∀ i, (t i).safe x) :
    (sumExpr l t).safe x := by
  induction l with
  | zero => trivial
  | succ l ih =>
    rw [sumExpr, Expr.safe]
    exact ⟨ht 0, ih (fun i => ht i.succ)⟩

theorem sumExpr_ops {l a : ℕ} {t : Fin l → Expr α} (ht : ∀ i, (t i).ops ≤ a) :
    (sumExpr l t).ops ≤ l * (a+1) + 1 := by
  induction l with
  | zero => simp [sumExpr, Expr.ops]
  | succ l ih =>
    rw [sumExpr, Expr.ops]
    calc
      _ ≤ a + (l * (a+1) + 1) + 1 :=
        Nat.add_le_add_right (Nat.add_le_add (ht 0) (ih (fun i => ht i.succ))) _
      _ = _ := by ring

end GraphClustering.UniformDyadic
