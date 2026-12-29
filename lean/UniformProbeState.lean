module

public import UniformProbeBlocks
public import TrialCostVector

/-! Finite registers for the probe history. A round reads the previous
frame, computes the projected column in a temporary vector, and uses it
to produce a direction and a score. The last update reads the direction.
Every output write and every expression node is charged. -/

@[expose] public section
namespace GraphClustering.UniformProbe

open NetEval
variable {n p k : ℕ} {ι : Type}

abbrev Row (n : ℕ) := Fin n → ℝ
abbrev Board (n p : ℕ) := Fin n → Row p

noncomputable def row (v : Probe.E n) : Row n := fun j => v j
noncomputable def entries (H : Probe.Rect n p) : Board n p :=
  fun i j => H (TrialCost.e j) i

inductive Slot (n p : ℕ)
  | K (i j : Fin n)
  | M (i : Fin n) (j : Fin p)
  | W (i j : Fin n)
  | Q (i : Fin (n+1)) (j : Fin p)
  | temp (j : Fin n)

structure State (n p : ℕ) where
  W : Board n n
  Q : Board (n+1) p
  scores : Row n

noncomputable def init (n : ℕ) (x : Row p) : State n p :=
  ⟨0,Function.update 0 0 x,0⟩

noncomputable def read (K : Board n n) (M : Board n p) (s : State n p) (v : Row n) :
    Slot n p → ℝ
  | .K i j => K i j
  | .M i j => M i j
  | .W i j => s.W i j
  | .Q i j => s.Q i j
  | .temp j => v j

def Agrees (s : State n p) (z : Probe.Hist n p) : Prop :=
  (∀ i, s.W i = row (Probe.W z i.val)) ∧ (∀ i, s.Q i = row (Probe.Q z i.val))

theorem update_eq {a : Board k n} {v : ℕ → Probe.E n} (h : ∀ i, a i = row (v i.val))
    (i : Fin k) (w : Probe.E n) (j : Fin k) :
    Function.update a i (row w) j = row (Function.update v i.val w j.val) := by
  by_cases hj : j = i
  · subst j; rw [Function.update_self,Function.update_self]
  · rw [Function.update_of_ne hj,Function.update_of_ne (mt Fin.ext hj),h]

theorem init_agrees (n : ℕ) (x : Probe.E p) :
    Agrees (init n (row x)) (Probe.initial x) :=
  ⟨fun _ => rfl,update_eq (v := 0) (fun _ => rfl) 0 x⟩

abbrev Code (ι : Type) (n : ℕ) := Fin n → Expr ι

noncomputable def evalRow (ρ : ι → ℝ) (c : Code ι n) : Row n :=
  fun i => (c i).eval ρ

def safeRow (ρ : ι → ℝ) (c : Code ι n) : Prop := ∀ i, (c i).safe ρ

def rowWork (c : Code ι n) := ∑ i, ((c i).ops + 1)

theorem rowWork_le {c : Code ι n} {b : ℕ} (h : ∀ i, (c i).ops ≤ b) :
    rowWork c ≤ n*(b+1) := by
  simpa [rowWork] using Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => Nat.add_le_add_right (h i) 1)

structure Round (n p : ℕ) where
  project : Code (Slot n p) n
  turn : Code (Slot n p) n
  advance : Code (Slot n p) p
  score : Expr (Slot n p)

namespace Round
variable (a : Round n p) (K : Board n n) (M : Board n p) (s : State n p)

noncomputable def projected := evalRow (read K M s 0) a.project

noncomputable def direction := evalRow (read K M s (a.projected K M s)) a.turn

noncomputable def next (i : Fin n) : State n p :=
  let u := a.projected K M s
  let w := evalRow (read K M s u) a.turn
  let q := evalRow (read K M s w) a.advance
  let r := a.score.eval (read K M s u)
  ⟨Function.update s.W i w, Function.update s.Q i.succ q, Function.update s.scores i r⟩

def safe : Prop :=
  safeRow (read K M s 0) a.project ∧
  safeRow (read K M s (a.projected K M s)) a.turn ∧
  safeRow (read K M s (a.direction K M s)) a.advance ∧
  a.score.safe (read K M s (a.projected K M s))

def work := n + rowWork a.project + rowWork a.turn + rowWork a.advance + (a.score.ops+1)

end Round

structure Body (n p : ℕ) where
  seed : Code (Fin p) p
  rounds : Fin n → Round n p

namespace Body
variable (a : Body n p) (K : Board n n) (x : Row p) (M : Board n p)

noncomputable def process : ℕ → State n p
  | 0 => init n (evalRow x a.seed)
  | i+1 =>
    let s := process i
    if hi : i < n then (a.rounds ⟨i,hi⟩).next K M s ⟨i,hi⟩ else s

def safe := safeRow x a.seed ∧ ∀ i : Fin n,
  (a.rounds i).safe K M (a.process K x M i.val)

def work := n*n + (n+1)*p + n + rowWork a.seed + ∑ i, (a.rounds i).work

end Body

end GraphClustering.UniformProbe
