module

public import TrialCostInverse
public import UniformDyadicBase

/-! Clipping programs use two read-only scalar registers, one read-only
matrix and a working matrix. A stage writes a new matrix, with all entries
reading the previous matrix. Each stage charges every scalar expression and
one write per entry. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
namespace GraphClustering.UniformClip

open Probe NetEval
variable {n : ℕ}

inductive Reg (n : ℕ)
  | r
  | D
  | given (i j : Fin n)
  | stored (i j : Fin n)

abbrev Code (n : ℕ) := Fin n → Fin n → Expr (Reg n)
abbrev Data (n : ℕ) := Fin n → Fin n → ℝ

noncomputable def regs (H : Data n) (r D : ℝ) (B : Data n) : Reg n → ℝ
  | .r => r
  | .D => D
  | .given i j => H i j
  | .stored i j => B i j

noncomputable def entries (H : Op n) : Data n := fun i j => H (TrialCost.e j) i

noncomputable def compute (ρ : Reg n → ℝ) (m : Code n) : Data n :=
  fun i j => (m i j).eval ρ

def valid (ρ : Reg n → ℝ) (m : Code n) : Prop :=
  ∀ i j, (m i j).safe ρ

def charge (m : Code n) : ℕ := ∑ i, ∑ j, ((m i j).ops + 1)

theorem charge_bound {m : Code n} {b : ℕ} (h : ∀ i j, (m i j).ops ≤ b) :
    charge m ≤ n * (n * (b + 1)) := by
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => Nat.add_le_add_right (h i j) 1
  simpa [charge] using hs

/-- The last stage in the list runs first. -/
noncomputable def run (H : Data n) (r D : ℝ) : List (Code n) → Data n
  | [] => 0
  | m :: ms => compute (regs H r D (run H r D ms)) m

def validRun (H : Data n) (r D : ℝ) : List (Code n) → Prop
  | [] => True
  | m :: ms => validRun H r D ms ∧ valid (regs H r D (run H r D ms)) m

structure Program (n : ℕ) where
  stages : List (Code n)

noncomputable def Program.eval (p : Program n) (H : Data n) (r D : ℝ) : Data n :=
  run H r D p.stages

def Program.safe (p : Program n) (H : Data n) (r D : ℝ) : Prop :=
  validRun H r D p.stages

/-- The leading term charges for a zero in each working register. -/
def Program.work (p : Program n) := n*n + (p.stages.map charge).sum

theorem work_bound {p : Program n} {b : ℕ} (h : ∀ m ∈ p.stages, charge m ≤ b) :
    p.work ≤ n*n + p.stages.length*b := by
  unfold Program.work
  apply Nat.add_le_add_left
  generalize p.stages = ms at *
  induction ms with
  | nil => simp
  | cons m ms ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm _ b]
    exact Nat.add_le_add (h m (by simp)) (ih (fun a ha => h a (List.mem_cons_of_mem _ ha)))

end GraphClustering.UniformClip
