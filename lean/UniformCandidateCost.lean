module

public import UniformCandidateProgram

/-! Count all input loads, scalar trees and comparisons even on rejected
rows. Charge the actual ordered survivor scans at every spacing. -/

@[expose] public section
namespace GraphClustering.UniformCandidate

open Degree CandidateNet Inference Cube NetEval
open CandidateNet.Work (Args Packet meshSize)
open UniformTrial (prepare)

variable {ℓ n : ℕ} {B : ℝ} {F : Classes ℓ} {g : Given}

namespace Program

/-- Double the expression node count to pay separately for comparisons
and branches. The last two terms allow for register traffic, packet writes,
checking the supplied coordinates, looping, and forming the two slacks. -/
def rowCost (c : Program ℓ n) (a : Row ℓ) : ℕ :=
  2 * ((∑ j, UniformTrial.charge (a j)) + UniformTrial.testWork ℓ) +
    2 * (moment ℓ).ops + 2 * c.strength.ops + 12*ℓ + 128

def filterCost (c : Program ℓ n) := (c.rows.map c.rowCost).sum + 1

noncomputable section
variable (c : Program ℓ n) (F : Classes ℓ) (B : ℝ)

/-- Charge radius formation, the row loop and thinning, and each output. -/
def visitCost (x : Args ℓ) :=
  c.filterCost + Work.selectWork c.sep (x.D*x.s) (c.kept F B x) +
    (c.visit F B x).length * (2*ℓ+8) + 16

def loopCost : ℕ → Args ℓ → ℕ
  | 0, _ => 1
  | k+1, x => c.visitCost F B x.halve + loopCost k x.halve + 12

end

noncomputable def work [NeZero ℓ] (c : Program ℓ n) (S : Setup F B)
    (a : CandidateNet.Info) (η : Param ℓ) :=
  2 * (Uniform.Horizon.program n).ops + 8 +
    c.loopCost F B (Uniform.Horizon.run n) ⟨η,a,S.radius,S.separation,1⟩

end Program

def core (ℓ : ℕ) :=
  Fintype.card (UniformTrial.Input ℓ) * (18*ℓ+23) + UniformTrial.testWork ℓ

def rowBound (ℓ n : ℕ) :=
  2 * (core ℓ * (n+1)) + 2 * (moment ℓ).ops + 2 * (256 * totalWork ℓ n 4) + 12*ℓ + 128

def visitBound (ℓ n : ℕ) :=
  (meshSize ℓ n * rowBound ℓ n + 1) +
    (1 + meshSize ℓ n * (meshSize ℓ n * (2 * (separation ℓ).ops + 8) + 9)) +
    meshSize ℓ n * (2*ℓ+8) + 16

def budget (ℓ n : ℕ) :=
  2 * (64*(n+1)^2) + 8 + (1 + n * (visitBound ℓ n + 12))

theorem row_cost (g : Given) (i : Index ℓ n) :
    (generate ℓ n g).rowCost (prepare i) ≤ rowBound ℓ n := by
  have hu : UniformTrial.work i ≤ core ℓ * (n+1) := UniformTrial.polynomial i
  have hv := Energy.generate_ops ℓ n
  unfold UniformTrial.work at hu
  simp only [Program.rowCost,generate,rowBound]
  omega

theorem filter_cost (ℓ n : ℕ) (g : Given) :
    (generate ℓ n g).filterCost ≤ meshSize ℓ n * rowBound ℓ n + 1 := by
  have aux (xs : List (Index ℓ n)) :
      ((xs.map prepare).map (generate ℓ n g).rowCost).sum ≤ xs.length * rowBound ℓ n := by
    induction xs with
    | nil => simp
    | cons i xs ih =>
      rw [List.map_cons,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,add_comm _ (rowBound ℓ n)]
      exact Nat.add_le_add (row_cost g i) ih
  rw [← (Uniform.indices_complete ℓ n).2.2]
  exact Nat.add_le_add_right (aux _) _

theorem visit_cost (n : ℕ) (g : Given) (x : Args ℓ) :
    (generate ℓ n g).visitCost F B x ≤ visitBound ℓ n := by
  let c := generate ℓ n g
  have hl : c.rows.length = meshSize ℓ n := by
    rw [show c.rows = (Uniform.indices ℓ n).map prepare from rfl,
      List.length_map,(Uniform.indices_complete ℓ n).2.2]
  have hh : (c.kept F B x).length ≤ meshSize ℓ n :=
    (List.length_filterMap_le _ _).trans_eq hl
  have hu : (c.visit F B x).length ≤ meshSize ℓ n :=
    (Work.select_length ..).trans hh
  have hv := Work.select_bound c.sep (x.D*x.s) (c.kept F B x) _ hh
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (filter_cost ℓ n g)
    (hv.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hh) 1)))
    (Nat.mul_le_mul_right _ hu)) _

theorem loop_cost (n : ℕ) (g : Given) (k : ℕ) (x : Args ℓ) :
    (generate ℓ n g).loopCost F B k x ≤ 1 + k * (visitBound ℓ n + 12) := by
  induction k generalizing x with
  | zero => simp [Program.loopCost]
  | succ k ih =>
    rw [Program.loopCost,Nat.succ_mul]
    have := visit_cost (F := F) (B := B) n g x.halve
    have := ih x.halve
    omega

theorem work_le [NeZero ℓ] (S : Setup F B) (g : Given) (hn : 0 < n)
    (a : CandidateNet.Info) (η : Param ℓ) :
    (generate ℓ n g).work S a η ≤ budget ℓ n := by
  rw [Program.work,Uniform.Horizon.run_eq hn]
  exact Nat.add_le_add (Nat.add_le_add_right
      (Nat.mul_le_mul_left 2 (Uniform.Horizon.program_ops n)) _)
    ((loop_cost n g _ _).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Work.levels_le hn)) 1))

end GraphClustering.UniformCandidate
