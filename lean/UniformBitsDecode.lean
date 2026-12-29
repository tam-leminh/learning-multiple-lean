module

public import UniformBitsDraw
public import UniformDyadicBase

/-! Converting an integer input back to a binary word, with all branches charged.
The static generator uses only the dimensions and the desired digit position. -/

@[expose] public section
open Finset
namespace GraphClustering.UniformBits
open GraphSample
variable {j k n m L R T : ℕ}
open NetEval
open UniformDyadic (natExpr natExpr_ops natExpr_eval natExpr_safe)
open Path.Color (bit)
variable {α : Type} {x : α → ℝ}

def lit (b : Bool) : Expr α := if b then .one else .zero

theorem lit_eval (x : α → ℝ) (b : Bool) : (lit b).eval x = bit b := by
  cases b <;> simp [lit,bit,Expr.eval]

theorem lit_ops (b : Bool) : (lit b : Expr α).ops = 1 := by
  cases b <;> rfl

theorem lit_safe (x : α → ℝ) (b : Bool) : (lit b).safe x := by
  cases b <;> trivial

def scan (a : α) (k : ℕ) (i : Fin k) : ℕ → Expr α
  | 0 => .zero
  | t+1 => .branch (natExpr t) (.var a) (lit (digits k t i)) (scan a k i t)

theorem scan_safe (a : α) (x : α → ℝ) (i : Fin k) (t : ℕ) :
    (scan a k i t).safe x := by
  induction t with
  | zero => trivial
  | succ t ih => exact ⟨natExpr_safe x _,trivial,lit_safe _ _,ih⟩

theorem scan_ops (a : α) (i : Fin k) (t : ℕ) :
    (scan a k i t).ops = t^2+3*t+1 := by
  induction t with
  | zero => rfl
  | succ t ih => rw [scan,Expr.ops,natExpr_ops,lit_ops,Expr.ops,ih]; ring

theorem scan_eval (a : α) (i : Fin k) {u t : ℕ} (hx : x a = u) (hu : u < t) :
    (scan a k i t).eval x = bit (digits k u i) := by
  induction t with
  | zero => omega
  | succ t ih =>
    rw [scan,Expr.eval,natExpr_eval,Expr.eval,hx]
    by_cases h : t ≤ u
    · rw [ite_eq_left (by exact_mod_cast h : (t:ℝ) ≤ u),lit_eval,show t=u by omega]
    · rw [ite_eq_right (by exact_mod_cast h : ¬ (t:ℝ) ≤ u)]
      exact ih (by omega)

def decodeExpr (a : α) (j : ℕ) (i : Fin (Path.Color.width j)) : Expr α :=
  scan a (width j) (Fin.cast (width_eq j).symm i) (2^width j)

def decodeCost (j : ℕ) := j * ((2*(j+1))^2 + 3*(2*(j+1)) + 1)

theorem decodeExpr_cost (a : α) (j : ℕ) :
    (∑ i, (decodeExpr a j i).ops) ≤ decodeCost j := by
  simp only [decodeExpr,scan_ops,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,width_eq]
  have h : 2^Path.Color.width j ≤ 2*(j+1) := by
    have hh := Path.Color.extra_le j
    unfold Path.Color.extra at hh
    omega
  unfold decodeCost
  gcongr
  exact Path.Color.width_le j

theorem decodeExpr_safe (a : α) (x : α → ℝ) (j : ℕ) (i : Fin (Path.Color.width j)) :
    (decodeExpr a j i).safe x := scan_safe _ _ _ _

theorem decodeExpr_wordCode (a : α) (j : ℕ)
    (v : Fin (j+1) ⊕ Fin (Path.Color.extra j)) (hx : x a = join j v)
    (i : Fin (Path.Color.width j)) :
    (decodeExpr a j i).eval x = bit ((wordCode j).symm v i) :=
  scan_eval _ _ hx (by rw [width_eq]; exact join_lt j v)

theorem decodeExpr_index (a : α) (n : ℕ) (u : Fin (BitPosterior.N n)) (hx : x a = u.val)
    (i : Fin (Path.Color.width (n^3))) :
    (decodeExpr a (n^3) i).eval x = bit ((index n).symm u i) :=
  scan_eval _ _ hx (by rw [width_eq,← BitPosterior.N_eq]; exact u.isLt)

theorem decodeExpr_read (a : α) (j : ℕ)
    (z : Path.Color.Word j) (hx : x a = read z) (i : Fin (Path.Color.width j)) :
    (decodeExpr a j i).eval x = bit (z i) := by
  rw [decodeExpr_wordCode _ _ (wordCode j z) (by rwa [wordCode_val]),Equiv.symm_apply_apply]

end GraphClustering.UniformBits
