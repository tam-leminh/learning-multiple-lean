module

public import UniformDyadicBase
public import GraphSweepCost

/-! The trial scale and fourth trace comparisons on the normalized matrix.
The generator works for arbitrary real entries, with no spectral assumptions. -/

@[expose] public section
namespace GraphClustering.UniformFourth

open NetEval UniformDyadic GraphSweepCost
variable {n : ℕ}

inductive Port (n : ℕ) where
  | entry (i j : Fin n)
  | scale
  | bound

abbrev E (n : ℕ) := Expr (Port n)

def sqEntry (i j : Fin n) : E n :=
  sumExpr n (fun k => .mul (.var (.entry i k)) (.var (.entry k j)))

def traceExpr (n : ℕ) : E n :=
  sumExpr n (fun i => sumExpr n (fun j => .mul (sqEntry i j) (sqEntry j i)))

def generate (n : ℕ) : E n :=
  .branch (.div .one (natExpr 2)) (.var .scale)
    (.branch (traceExpr n) (.mul (.var .bound) (natExpr n)) .one .zero) .zero

def input (z K : ℝ) (H : Path.Mat n) : Port n → ℝ
  | .entry i j => H i j
  | .scale => z
  | .bound => K

theorem sqEntry_eval (z K : ℝ) (H : Path.Mat n) (i j : Fin n) :
    (sqEntry i j).eval (input z K H) = (H^2) i j := by
  simp only [sqEntry,sumExpr_eval,Expr.eval,input,pow_two,Matrix.mul_apply]

theorem trace_eval (z K : ℝ) (H : Path.Mat n) :
    (traceExpr n).eval (input z K H) = (H^4).trace := by
  rw [show (4:ℕ) = 2+2 by decide,pow_add]
  simp only [traceExpr,sumExpr_eval,Expr.eval,sqEntry_eval,Matrix.trace,Matrix.diag_apply,
    Matrix.mul_apply]

noncomputable def run (a : E n) (z K : ℝ) (H : Path.Mat n) : Bool :=
  decide (1 ≤ a.eval (input z K H))

theorem run_eq (z K : ℝ) (H : Path.Mat n) :
    run (generate n) z K H = true ↔ 1/2 ≤ z ∧ (H^4).trace ≤ K * n := by
  simp only [run,generate,decide_eq_true_eq,Expr.eval,input,trace_eval,natExpr_eval,
    Nat.cast_ofNat]
  split_ifs <;> simp_all only [le_refl,not_le.mpr zero_lt_one, true_and, false_and]

theorem generate_safe (x : Port n → ℝ) : (generate n).safe x := by
  have hs (i j : Fin n) : (sqEntry i j).safe x :=
    sumExpr_safe (fun _ => ⟨trivial,trivial⟩)
  have ht : (traceExpr n).safe x :=
    sumExpr_safe (fun i => sumExpr_safe (fun j => ⟨hs i j,hs j i⟩))
  exact ⟨⟨trivial,natExpr_safe x 2,by rw [natExpr_eval]; norm_num⟩,trivial,
    ⟨ht,⟨trivial,natExpr_safe x n⟩,trivial,trivial⟩,trivial⟩

def work (n : ℕ) := n*(n*(2*(n*4+1)+2)+2)+2*n+32

theorem work_le (n : ℕ) : (generate n).ops + 1 ≤ work n := by
  have hs (i j : Fin n) : (sqEntry i j).ops ≤ n*4+1 :=
    sumExpr_ops (a := 3) (fun _ => le_rfl)
  have ht : (traceExpr n).ops ≤ n*(n*(2*(n*4+1)+2)+2)+1 := by
    refine sumExpr_ops (a := n*(2*(n*4+1)+2)+1) (fun i => ?_)
    refine sumExpr_ops (a := 2*(n*4+1)+1) (fun j => ?_)
    rw [Expr.ops,two_mul]
    exact Nat.add_le_add_right (Nat.add_le_add (hs i j) (hs j i)) 1
  simp only [generate,Expr.ops,natExpr_ops,work]
  omega

theorem work_poly : Poly (fun n _ => work n) := by
  have h := ((const 2).mul ((rows.mul (const 4)).add (const 1))).add (const 2)
  exact ((rows.mul ((rows.mul h).add (const 2))).add ((const 2).mul rows)).add (const 32)

end GraphClustering.UniformFourth
