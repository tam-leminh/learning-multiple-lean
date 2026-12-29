module

public import UniformCandidateEnergy

/-! Charge every node of the generated strength expression, including
all repetitions of the integer powers and factorial constructions. -/

@[expose] public section
namespace GraphClustering.UniformCandidate.Energy
open Degree NetEval UniformExp

variable {ℓ n : ℕ}

theorem avgRate_ops (ℓ : ℕ) : (avgRate ℓ).ops ≤ 4*ℓ+1 := by
  exact (ops_sumExpr (B := 3) (f := fun i : Fin ℓ =>
    Expr.mul (.var (Slot.weight i)) (.var (.rate i))) (fun _ => le_rfl)).trans_eq (by ring)

theorem ratio_ops (ℓ : ℕ) : (ratio ℓ).ops ≤ 12*ℓ+3 := by
  rw [ratio,Expr.ops]
  have h := ops_sumExpr (B := 7) (f := fun i : Fin ℓ =>
    Expr.mul (.var (Slot.weight i)) (powExpr (.var (.rate i)) 2)) (fun _ => le_rfl)
  have := avgRate_ops ℓ
  omega

theorem sizeMass_ops (ℓ n k : ℕ) : (sizeMass ℓ n k).ops ≤ 18 * rowWork ℓ n 4 k := by
  simp only [sizeMass,Expr.ops,ops_natExpr]
  have := ops_massExpr ℓ n 4 k
  have := work_bounds ℓ n 4 k
  have := avgRate_ops ℓ
  omega

theorem average_ops (n k : ℕ) (s : Fin ℓ → Slot ℓ) :
    (average n k s).ops ≤ 21 * avgWork ℓ n 4 k := by
  refine (ops_sumExpr (B := 18 * rowWork ℓ n 4 k + 2)
    (f := fun i => Expr.mul (posteriorExpr n 4 k i) (.var (s i))) ?_).trans ?_
  · intro i
    rw [Expr.ops,Expr.ops]
    have := ops_posteriorExpr_row n 4 k i
    omega
  have := (work_bounds ℓ n 4 k).2.2.1
  unfold avgWork
  nlinarith

theorem moment_ops (n : ℕ) {w : ℕ → Expr (Slot ℓ)}
    (hw : ∀ k, (w k).ops ≤ 18 * rowWork ℓ n 4 k) (s : Fin ℓ → Slot ℓ) :
    (moment n w s).ops ≤ 65 * totalWork ℓ n 4 := by
  refine (ops_sumExpr (B := 64 * avgWork ℓ n 4 n)
    (f := fun k : Fin n => Expr.mul (w k.val) (powExpr (average n k.val s) 2)) ?_).trans ?_
  · intro k
    rw [Expr.ops,ops_powExpr]
    have := hw k.val
    have := work_bounds ℓ n 4 k.val
    have := average_ops n k.val s
    have := avgWork_mono ℓ n 4 k.isLt.le
    omega
  have := work_bounds ℓ n 4 n
  have hh : 1 ≤ avgWork ℓ n 4 n := by omega
  unfold totalWork
  nlinarith

theorem generate_ops (ℓ n : ℕ) : (generate ℓ n).ops ≤ 256 * totalWork ℓ n 4 := by
  simp only [generate,Expr.ops,interactionSq,ops_powExpr]
  have hh : ∀ k, (massExpr ℓ n 4 k).ops ≤ 18 * rowWork ℓ n 4 k :=
    fun k => (ops_massExpr ℓ n 4 k).trans (by omega)
  have := moment_ops n hh Slot.q
  have := moment_ops n (sizeMass_ops ℓ n) Slot.r
  have := avgRate_ops ℓ
  have := ratio_ops ℓ
  have := work_bounds ℓ n 4 n
  have ha : avgWork ℓ n 4 n ≤ totalWork ℓ n 4 :=
    Nat.le_mul_of_pos_left _ (by omega : 0 < n+1)
  omega

end GraphClustering.UniformCandidate.Energy
