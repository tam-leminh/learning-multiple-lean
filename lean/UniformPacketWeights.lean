module

public import UniformHorizon
public import UniformLemma31
public import CycleSearchTail

/-! Uniform arithmetic for the three scalar quantities at a search level.
The unpenalized score and the clock use the same harmonic weights. The
penalty uses the integer ceiling of a binary logarithm. -/

@[expose] public section
namespace GraphClustering.UniformPacket
open Finset GraphClustering.Cycle NetEval UniformDyadic

variable {α : Type} {M m n p j k : ℕ}

theorem sum_cut (M : ℕ) (f : ℕ → ℝ) :
    (∑ i : Fin M, if 3 ≤ i.val+1 then f (i.val+1) else 0) = ∑ k ∈ Icc 3 M, f k := by
  rw [← sum_filter]
  refine sum_bij (fun i _ => i.val+1) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    exact mem_Icc.mpr ⟨(mem_filter.mp hi).2,i.isLt⟩
  · intro i _ j _ he
    exact Fin.ext (Nat.succ.inj he)
  · intro k hk
    obtain ⟨hl,hr⟩ := mem_Icc.mp hk
    refine ⟨⟨k-1,by omega⟩,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩ <;> dsimp <;> omega

def term (k : ℕ) (a : Expr α) : Expr α :=
  if 3 ≤ k then .mul (.div .one (.mul (.add .one .one) (natExpr k))) a else .zero

theorem term_eval (x : α → ℝ) (k : ℕ) (a : Expr α) :
    (term k a).eval x = if 3 ≤ k then 1 / (2 * (k:ℝ)) * a.eval x else 0 := by
  unfold term
  split <;> norm_num [Expr.eval,natExpr_eval]

theorem term_safe {x : α → ℝ} (k : ℕ) {a : Expr α} (ha : a.safe x) :
    (term k a).safe x := by
  unfold term
  split
  next hk =>
    refine ⟨⟨trivial,⟨⟨trivial,trivial⟩,natExpr_safe _ _⟩,?_⟩,ha⟩
    rw [Expr.eval,natExpr_eval,Expr.eval,Expr.eval]
    positivity
  · trivial

theorem term_ops {a : Expr α} (ha : a.ops = 1) (hk : k ≤ M) :
    (term k a).ops ≤ 2*M+9 := by
  unfold term
  split <;> simp only [Expr.ops,natExpr_ops,ha] <;> omega

def weights (M : ℕ) : Expr (Fin M) :=
  sumExpr M fun i => term (i.val+1) (.var i)

def clock (m M : ℕ) : Expr Empty :=
  .mul (natExpr m) (sumExpr M fun i => term (i.val+1) .one)

def penalty (j : ℕ) : Expr Empty :=
  natExpr (10 * Nat.clog 2 (j+1))

def weightCost (M : ℕ) := M * (2*M+10) + 1

theorem weights_eval (X : ScoreInput n p) (M : ℕ) :
    (weights M).eval (fun i => cycle (i.val+1) X.H X.Y) =
      weightedScore M (fun _ => 1) X.H X.Y := by
  simp only [weights,sumExpr_eval,term_eval,Expr.eval]
  exact sum_cut M (fun k => 1 / (2 * (k:ℝ)) * cycle k X.H X.Y)

theorem clock_eval (m j : ℕ) :
    (clock m (4^j)).eval Empty.elim = cycleTime m j := by
  simp only [clock,Expr.eval,natExpr_eval,sumExpr_eval,term_eval,mul_one,cycleTime]
  exact congrArg ((m:ℝ) * ·) (sum_cut (4^j) fun k => 1 / (2 * (k:ℝ)))

theorem penalty_eval (j : ℕ) : (penalty j).eval Empty.elim = searchPenalty j := by
  have he := Uniform.Horizon.ceil_eq_clog (Nat.succ_pos j)
  rw [Nat.cast_succ,add_comm (j:ℝ)] at he
  rw [penalty,natExpr_eval,Nat.cast_mul,searchPenalty,he]
  norm_num

theorem weights_safe (x : Fin M → ℝ) : (weights M).safe x :=
  sumExpr_safe fun _ => term_safe _ trivial

theorem clock_safe (m M : ℕ) : (clock m M).safe Empty.elim :=
  ⟨natExpr_safe _ _,sumExpr_safe fun _ => term_safe _ trivial⟩

theorem penalty_safe (j : ℕ) : (penalty j).safe Empty.elim :=
  natExpr_safe _ _

theorem weights_ops (M : ℕ) : (weights M).ops ≤ weightCost M :=
  sumExpr_ops (a := 2*M+9) (fun i => term_ops rfl i.isLt)

theorem clock_ops (m M : ℕ) :
    (clock m M).ops ≤ 2*m+1 + weightCost M + 1 := by
  rw [clock,Expr.ops,natExpr_ops]
  exact Nat.add_le_add_right (Nat.add_le_add_left
    (sumExpr_ops (a := 2*M+9) (fun i => term_ops rfl i.isLt)) _) _

theorem penalty_ops (j : ℕ) : (penalty j).ops ≤ 20*(j+1)+1 := by
  have hc : Nat.clog 2 (j+1) ≤ j+1 := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  rw [penalty,natExpr_ops]
  omega

end GraphClustering.UniformPacket
