module

public import CycleSearchHorizon
public import UniformDyadicBase

/-! Compute J* using the single design constant log 2. Two square roots
give the fourth root. A bounded scan returns the largest admissible positive
integer, or zero when the defining bound is negative. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
namespace GraphClustering.Uniform.Horizon

open Real GraphClustering.Cycle
open GraphClustering.UniformDyadic (natExpr natExpr_eval natExpr_ops natExpr_safe)

noncomputable def design (_ : Unit) := log 2

def timeExpr (n : ℕ) : NetEval.Expr Unit :=
  .div (.mul (.var ()) (natExpr (Nat.clog 2 n))) (natExpr 6)

def threshold (n : ℕ) : NetEval.Expr Unit :=
  .div (.sub (timeExpr n) (.sqrt (.sqrt (timeExpr n)))) (.var ())

def scan (e : NetEval.Expr Unit) : ℕ → NetEval.Expr Unit
  | 0 => .zero
  | j+1 => .branch (natExpr (j+1)) e (natExpr (j+1)) (scan e j)

/-- The generator itself uses only integer data. -/
def program (n : ℕ) := scan (threshold n) (Nat.clog 2 n)

/-- The same scan with an integer return register. -/
def chooseIndex (test : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | j+1 => if test (j+1) then j+1 else chooseIndex test j

noncomputable def run (n : ℕ) : ℕ :=
  chooseIndex (fun j => decide ((natExpr j).eval design ≤ (threshold n).eval design))
    (Nat.clog 2 n)

theorem ceil_eq_clog {n : ℕ} (hn : 0 < n) :
    ⌈log n / log 2⌉₊ = Nat.clog 2 n := by
  have he (k : ℕ) : ⌈log n / log 2⌉₊ ≤ k ↔ Nat.clog 2 n ≤ k := by
    rw [Nat.clog_le_iff_le_pow (by decide),Nat.ceil_le,
      div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2)),← Real.log_pow,
      Real.log_le_log_iff (by positivity) (by positivity)]
    exact_mod_cast Iff.rfl
  exact le_antisymm ((he _).mpr le_rfl) ((he _).mp le_rfl)

theorem timeExpr_eval {n : ℕ} (hn : 0 < n) :
    (timeExpr n).eval design = roundedTime n := by
  simp only [timeExpr,NetEval.Expr.eval,natExpr_eval,design,roundedTime,ceil_eq_clog hn]
  norm_num

theorem timeExpr_nonneg (n : ℕ) : 0 ≤ (timeExpr n).eval design := by
  have h : 0 < log 2 := Real.log_pos (by norm_num)
  simp only [timeExpr,NetEval.Expr.eval,natExpr_eval,design]
  positivity

theorem threshold_eval {n : ℕ} (hn : 0 < n) :
    (threshold n).eval design =
      (roundedTime n - (roundedTime n)^(1/4:ℝ)) / log 2 := by
  have h := timeExpr_nonneg n
  rw [timeExpr_eval hn] at h
  simp only [threshold,NetEval.Expr.eval,timeExpr_eval hn,design,Real.sqrt_eq_rpow]
  rw [← Real.rpow_mul h]
  norm_num

theorem threshold_le (n : ℕ) : (threshold n).eval design ≤ Nat.clog 2 n := by
  have hp : 0 < log 2 := Real.log_pos (by norm_num)
  change ((timeExpr n).eval design - √(√((timeExpr n).eval design))) / log 2 ≤ _
  rw [div_le_iff₀ hp]
  refine (sub_le_self _ (sqrt_nonneg _)).trans ?_
  simp only [timeExpr,NetEval.Expr.eval,natExpr_eval,design]
  norm_num
  linarith only [mul_nonneg hp.le (Nat.cast_nonneg (α := ℝ) (Nat.clog 2 n))]

theorem scan_eval (e : NetEval.Expr Unit) (x : Unit → ℝ) (k : ℕ) :
    (scan e k).eval x = (min k ⌊e.eval x⌋₊ : ℕ) := by
  induction k with
  | zero => simp [scan,NetEval.Expr.eval]
  | succ k ih =>
    rw [scan,NetEval.Expr.eval,natExpr_eval,ih]
    simp only [← Nat.le_floor_iff' (Nat.succ_ne_zero k)]
    split
    · rename_i h
      rw [min_eq_left h]
    · rename_i h
      rw [min_eq_right (by omega : ⌊e.eval x⌋₊ ≤ k),
        min_eq_right (by omega : ⌊e.eval x⌋₊ ≤ k+1)]

theorem program_eval {n : ℕ} (hn : 0 < n) :
    (program n).eval design = (searchHorizon n : ℝ) := by
  have hb : ⌊(threshold n).eval design⌋₊ ≤ Nat.clog 2 n := by
    simpa using Nat.floor_mono (threshold_le n)
  rw [program,scan_eval,min_eq_right hb,threshold_eval hn]
  rfl

theorem scan_index (e : NetEval.Expr Unit) (x : Unit → ℝ) (k : ℕ) :
    (scan e k).eval x =
      (chooseIndex (fun j => decide ((natExpr j).eval x ≤ e.eval x)) k : ℝ) := by
  induction k with
  | zero => simp [scan,NetEval.Expr.eval,chooseIndex]
  | succ k ih =>
    rw [scan,NetEval.Expr.eval,ih,chooseIndex]
    simp only [decide_eq_true_eq,Nat.cast_ite,natExpr_eval]

theorem run_eq {n : ℕ} (hn : 0 < n) : run n = searchHorizon n := by
  apply Nat.cast_injective (R := ℝ)
  exact (scan_index (threshold n) design (Nat.clog 2 n)).symm.trans (program_eval hn)

theorem program_safe (n : ℕ) : (program n).safe design := by
  have h : (timeExpr n).safe design :=
    ⟨⟨trivial,natExpr_safe _ _⟩,natExpr_safe _ _,by rw [natExpr_eval]; norm_num⟩
  have ht : (threshold n).safe design :=
    ⟨⟨h,⟨⟨h,timeExpr_nonneg _⟩,sqrt_nonneg _⟩⟩,trivial,Real.log_pos (by norm_num)⟩
  unfold program
  generalize Nat.clog 2 n = k
  induction k with
  | zero => trivial
  | succ k ih => exact ⟨natExpr_safe _ _,ht,natExpr_safe _ _,ih⟩

theorem scan_ops (e : NetEval.Expr Unit) (k : ℕ) :
    (scan e k).ops = 2*k^2+5*k+k*e.ops+1 := by
  induction k with
  | zero => simp [scan,NetEval.Expr.ops]
  | succ k ih =>
    rw [scan,NetEval.Expr.ops,natExpr_ops,ih]
    ring

theorem program_count (n : ℕ) :
    (program n).ops = 6*(Nat.clog 2 n)^2+44*Nat.clog 2 n+1 := by
  simp only [program,scan_ops,threshold,timeExpr,NetEval.Expr.ops,natExpr_ops]
  ring

theorem program_ops (n : ℕ) : (program n).ops ≤ 64*(n+1)^2 := by
  have hc : Nat.clog 2 n ≤ n := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  rw [program_count]
  nlinarith [Nat.pow_le_pow_left hc 2]

end GraphClustering.Uniform.Horizon
