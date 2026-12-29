module

public import UniformColors
public import UniformDyadicBase

/-! Walk lengths by comparison, with the class parameter as the only
real input. No logarithm, rounding primitive or prior cutoff is used. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
namespace GraphClustering.UniformColors.Cutoff

open Filter Path.Basis Path.Color NetEval
open UniformDyadic (natExpr natExpr_eval natExpr_safe natExpr_ops power power_eval power_safe power_ops)
variable {n j k : ℕ} {B : ℝ}

def test (n j : ℕ) : Expr Unit := .mul (natExpr n) (power (.var ()) (3*j))

/-- Inspect j through j+k-1, with j+k the fallback answer. -/
def scan (n : ℕ) : ℕ → ℕ → Expr Unit
  | j, 0 => natExpr j
  | j, k+1 => .branch (test n j) .one (natExpr j) (scan n (j+1) k)

/-- Use the same default as the statistical rule outside the design interval. -/
def program (n : ℕ) : Expr Unit :=
  .branch (.var ()) .zero .one (.branch .one (.var ()) .one (scan n 1 n))

/-- The instruction loop with a natural output for allocating the arrays. -/
def index (a : ℕ → Bool) : ℕ → ℕ → ℕ
  | j, 0 => j
  | j, k+1 => if a j then j else index a (j+1) k

noncomputable def run (n : ℕ) (B : ℝ) : ℕ :=
  if B ≤ 0 then 1 else if 1 ≤ B then 1 else
    index (fun i => decide ((test n i).eval (fun _ => B) ≤ 1)) 1 n

theorem test_eval (n j : ℕ) (B : ℝ) :
    (test n j).eval (fun _ => B) = (n:ℝ)*B^(3*j) := by
  rw [test,Expr.eval,natExpr_eval,power_eval,Expr.eval]

theorem scan_index (n j k : ℕ) (B : ℝ) :
    (scan n j k).eval (fun _ => B) =
      (index (fun i => decide ((test n i).eval (fun _ => B) ≤ 1)) j k : ℝ) := by
  induction k generalizing j with
  | zero => rw [scan,index,natExpr_eval]
  | succ k ih =>
    rw [scan,Expr.eval,index,ih,Expr.eval,natExpr_eval]
    simp only [decide_eq_true_eq,Nat.cast_ite]

theorem program_run (n : ℕ) (B : ℝ) :
    (program n).eval (fun _ => B) = (run n B : ℝ) := by
  simp only [program,Expr.eval,run,scan_index,Nat.cast_ite,Nat.cast_one]

theorem index_cutoff (h₀ : 0 < B) (h₁ : B < 1) (hj : 1 ≤ j)
    (hlo : j ≤ walkCutoff n B) (hhi : walkCutoff n B ≤ j+k) :
    index (fun i => decide ((test n i).eval (fun _ => B) ≤ 1)) j k = walkCutoff n B := by
  induction k generalizing j with
  | zero => rw [index]; omega
  | succ k ih =>
    rw [index]
    simp only [test_eval n j B,decide_eq_true_eq]
    split
    · rename_i h
      apply Nat.le_antisymm hlo
      rw [walkCutoff,dite_eq_left ⟨h₀,h₁⟩]
      exact Nat.find_min' _ ⟨hj,h⟩
    · rename_i h
      refine ih (j := j+1) (by omega) ?_ (by omega)
      have hne : j ≠ walkCutoff n B := by
        rintro rfl
        exact h (walkCutoff_spec n h₀ h₁).2.1
      omega

theorem run_eq_of_le (h : walkCutoff n B ≤ n+1) : run n B = walkCutoff n B := by
  rcases le_or_gt B 0 with h₀|h₀
  · rw [run,ite_eq_left h₀,walkCutoff,dite_eq_right (fun he => h₀.not_gt he.1)]
  rcases le_or_gt 1 B with h₁|h₁
  · rw [run,ite_eq_right h₀.not_ge,ite_eq_left h₁,walkCutoff,dite_eq_right (fun he => h₁.not_gt he.2)]
  rw [run,ite_eq_right h₀.not_ge,ite_eq_right h₁.not_ge]
  exact index_cutoff h₀ h₁ le_rfl (walkCutoff_spec n h₀ h₁).1 (by omega)

theorem run_eq (h₀ : 0 < B) (h₁ : B < 1) :
    ∀ᶠ n : ℕ in atTop, run n B = walkCutoff n B := by
  obtain ⟨_,ht⟩ := table_length_power h₀ h₁
  filter_upwards [ht] with n hn
  have hl := (hn (walkCutoff n B) (walkCutoff_spec n h₀ h₁).2.2).1
  exact run_eq_of_le (by omega)

theorem eventually_eq (B : ℝ) : ∀ᶠ n : ℕ in atTop, run n B = walkCutoff n B := by
  by_cases h : 0 < B ∧ B < 1
  · exact run_eq h.1 h.2
  exact Eventually.of_forall fun n => run_eq_of_le (by rw [walkCutoff,dite_eq_right h]; omega)

theorem program_eval (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, (program n).eval (fun _ => B) = (walkCutoff n B : ℝ) := by
  filter_upwards [eventually_eq B] with n hn
  rw [program_run,hn]

theorem scan_safe (n j k : ℕ) (x : Unit → ℝ) : (scan n j k).safe x := by
  induction k generalizing j with
  | zero => exact natExpr_safe _ _
  | succ k ih =>
    exact ⟨⟨natExpr_safe _ _,power_safe (t := .var ()) trivial _⟩,trivial,natExpr_safe _ _,ih _⟩

theorem program_safe (n : ℕ) (B : ℝ) : (program n).safe (fun _ => B) :=
  ⟨trivial,trivial,trivial,trivial,trivial,trivial,scan_safe ..⟩

theorem scan_ops (h : j+k ≤ n+1) :
    (scan n j k).ops ≤ k*(10*n+16)+2*n+3 := by
  induction k generalizing j with
  | zero => rw [scan,natExpr_ops,zero_mul]; omega
  | succ k ih =>
    have hh := ih (j := j+1) (by omega)
    simp only [scan,Expr.ops,test,natExpr_ops,power_ops,Nat.succ_mul k]
    omega

theorem program_ops (n : ℕ) : (program n).ops ≤ 16*(n+1)^2 := by
  simp only [program,Expr.ops]
  nlinarith only [scan_ops (n := n) (j := 1) (k := n) (by omega),Nat.zero_le n,
    Nat.zero_le (n^2)]

end GraphClustering.UniformColors.Cutoff
