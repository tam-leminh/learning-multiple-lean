module

public import UniformDyadicBase

/-! Lookup of the exact exponential of a fitted rate. The expression
depends only on the fixed scale and the sample size. The fit is supplied
as a real input, so its index need not be available to the generator. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
namespace GraphClustering.UniformDyadic

open NetEval
variable {α : Type*} {x : α → ℝ}

def denom (d n : ℕ) := d * 2 ^ Nat.clog 2 n

def onGrid (d n : ℕ) (y : ℝ) : Prop :=
  ∃ i : Fin (d * denom d n), y = (i.val : ℝ) / (denom d n : ℝ)

/-- Each candidate exponential uses the same literal and a sequence of
square roots. No value read from the fit is used in a square root. -/
def gridExp (a : Expr α) (n i : ℕ) : Expr α :=
  power (roots a (Nat.clog 2 n)) i

def search (N n : ℕ) (a y : Expr α) : ℕ → Expr α
  | 0 => .one
  | j+1 => .branch (natExpr j) (.mul y (natExpr N)) (gridExp a n j) (search N n a y j)

def rateExp (d n : ℕ) (a y : Expr α) : Expr α :=
  search (denom d n) n a y (d * denom d n)

theorem gridExp_eval {a : Expr α} {d : ℕ}
    (ha : a.eval x = Real.exp (-1 / (d : ℝ))) (n i : ℕ) :
    (gridExp a n i).eval x = Real.exp (- ((i : ℝ) / (denom d n : ℝ))) := by
  rw [gridExp, power_eval, roots_eval ha, ← Real.exp_natCast_mul, denom,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, div_div, ← mul_div_assoc]
  ring_nf

theorem search_eval {a y : Expr α} {n N i : ℕ} (hy : y.eval x * (N : ℝ) = i)
    {m : ℕ} (hi : i < m) : (search N n a y m).eval x = (gridExp a n i).eval x := by
  induction m with
  | zero => omega
  | succ j ih =>
    simp only [search, Expr.eval, natExpr_eval, hy, Nat.cast_le]
    split
    · obtain rfl : j = i := by omega
      rfl
    · exact ih (by omega)

theorem rateExp_eval {a y : Expr α} {d n : ℕ}
    (ha : a.eval x = Real.exp (-1 / (d : ℝ))) (hy : onGrid d n (y.eval x)) :
    (rateExp d n a y).eval x = Real.exp (-y.eval x) := by
  obtain ⟨i, hi⟩ := hy
  have hN : denom d n ≠ 0 := by
    intro h
    have : 0 < d * denom d n := (Nat.zero_le i.val).trans_lt i.isLt
    rw [h, Nat.mul_zero] at this
    omega
  have he : y.eval x * (denom d n : ℝ) = (i.val : ℝ) := by
    rw [hi, div_mul_cancel₀ _ (by exact_mod_cast hN)]
  rw [rateExp, search_eval he i.isLt, gridExp_eval ha, hi]

theorem search_safe {a y : Expr α} {u : ℝ} (ha : a.eval x = Real.exp u)
    (hsa : a.safe x) (hsy : y.safe x) (N n m : ℕ) : (search N n a y m).safe x := by
  induction m with
  | zero => trivial
  | succ j ih =>
    rw [search, Expr.safe, Expr.safe, gridExp]
    exact ⟨natExpr_safe x j, ⟨hsy, natExpr_safe x N⟩,
      power_safe (roots_safe hsa ha _) j, ih⟩

theorem rateExp_safe {a y : Expr α} {u : ℝ} (ha : a.eval x = Real.exp u)
    (hsa : a.safe x) (hsy : y.safe x) (d n : ℕ) : (rateExp d n a y).safe x :=
  search_safe ha hsa hsy _ _ _

theorem denom_le (d n : ℕ) : denom d n ≤ d * (2*n+1) := by
  apply Nat.mul_le_mul_left
  by_cases hn : 1 < n
  · have hp := Nat.clog_pos (by decide : 1 < 2) hn
    have hh : 2^(Nat.clog 2 n - 1) < n := Nat.pow_pred_clog_lt_self 2 hn
    calc
      _ = 2^(Nat.clog 2 n - 1) * 2 := by
        rw [← pow_succ, Nat.sub_add_cancel hp]
      _ ≤ _ := by omega
  · rw [Nat.clog_of_right_le_one (by omega : n ≤ 1), pow_zero]
    omega

def branchCost (n B : ℕ) := (2*B+1) + (1 + (2*B+1) + 1) + (B * (1+n+1) + 1) + 1

theorem search_ops (a y : α) (n N B m : ℕ) (hN : N ≤ B) (hm : m ≤ B) :
    (search N n (.var a) (.var y) m).ops ≤ m * branchCost n B + 1 := by
  induction m with
  | zero => simp [search, Expr.ops]
  | succ j ih =>
    rw [search, Expr.ops, natExpr_ops, Expr.ops, Expr.ops, natExpr_ops, gridExp, power_ops,
      roots_ops, Expr.ops]
    have hc : Nat.clog 2 n ≤ n := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
    have hr : j * (1 + Nat.clog 2 n + 1) ≤ B * (1+n+1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have := ih (by omega)
    rw [Nat.succ_mul j (branchCost n B)]
    unfold branchCost at *
    omega

/-- Explicit polynomial work bound, including both sides of every test. -/
def rateCost (d n : ℕ) :=
  let B := (d+1) * d * (2*n+1)
  B * branchCost n B + 1

theorem rateExp_ops (d n : ℕ) (a y : α) :
    (rateExp d n (.var a) (.var y)).ops ≤ rateCost d n := by
  let B := (d+1) * d * (2*n+1)
  have he : (d+1) * denom d n ≤ B := by
    unfold B
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (denom_le d n)
  have hN : denom d n ≤ B := by rw [Nat.succ_mul] at he; omega
  have hm : d * denom d n ≤ B := by rw [Nat.succ_mul] at he; omega
  exact (search_ops a y n _ B _ hN hm).trans (Nat.add_le_add_right
    (Nat.mul_le_mul_right (branchCost n B) hm) _)

end GraphClustering.UniformDyadic
