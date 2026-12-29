module

public import CycleDAG
public import Mathlib.Order.Filter.Basic

/-! Realize function-valued straight-line certificates as finite instruction lists. Each instruction reads fixed earlier registers or inputs. -/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical
namespace GraphClustering.GraphPacket

open Cycle.Compute
variable {I Ω : Type}

/-- A relative address of zero is the most recently computed real. -/
inductive Ref (I : Type)
  | input (i : I)
  | lit (c : ℝ)
  | reg (k : ℕ)

inductive Op (I : Type)
  | add (a b : Ref I)
  | sub (a b : Ref I)
  | mul (a b : Ref I)
  | div (a b : Ref I)
  | sqrt (a : Ref I)

abbrev Bank := ℕ → ℝ

def Ref.get (x : I → ℝ) (b : Bank) : Ref I → ℝ
  | .input i => x i
  | .lit c => c
  | .reg k => b k

def Ref.bound (k : ℕ) : Ref I → Prop
  | .reg i => i < k
  | _ => True

def Op.eval (x : I → ℝ) (b : Bank) : Op I → ℝ
  | .add r s => r.get x b + s.get x b
  | .sub r s => r.get x b - s.get x b
  | .mul r s => r.get x b * s.get x b
  | .div r s => r.get x b / s.get x b
  | .sqrt r => Real.sqrt (r.get x b)

def Op.safe (x : I → ℝ) (b : Bank) (k : ℕ) : Op I → Prop
  | .add r s | .sub r s | .mul r s => r.bound k ∧ s.bound k
  | .div r s => r.bound k ∧ s.bound k ∧ s.get x b ≠ 0
  | .sqrt r => r.bound k ∧ 0 ≤ r.get x b

/-- Programs store their last instruction first. Each instruction contributes one
arithmetic operation. The operands are fixed wires. -/
abbrev Code (I : Type) := List (Op I)

def push (b : Bank) (v : ℝ) : Bank
  | 0 => v
  | i+1 => b i

def run (x : I → ℝ) : Code I → Bank
  | [] => fun _ => 0
  | op :: code =>
    let b := run x code
    push b (op.eval x b)

def safe (x : I → ℝ) : Code I → Prop
  | [] => True
  | op :: code => safe x code ∧ op.safe x (run x code) code.length

def Ref.next : Ref I → Ref I
  | .reg i => .reg (i+1)
  | .lit c => .lit c
  | .input i => .input i

def Holds (x : Ω → I → ℝ) (code : Code I) (f : Ω → ℝ) : Prop :=
  ∃ r : Ref I, r.bound code.length ∧ ∀ w, r.get (x w) (run (x w) code) = f w

theorem Holds.next {x : Ω → I → ℝ} {code : Code I} {f : Ω → ℝ}
    (h : Holds x code f) (op : Op I) : Holds x (op :: code) f := by
  obtain ⟨r,hr,he⟩ := h
  refine ⟨r.next,?_,?_⟩
  · cases r <;> simp [Ref.next,Ref.bound] at hr ⊢
    exact hr
  · intro w
    cases r <;> exact he w

theorem gate_op {x : Ω → I → ℝ} {code : Code I} {f : Ω → ℝ} {T : Set (Ω → ℝ)}
    {a b : ℕ} (h : ∀ g ∈ T, Holds x code g) (hg : Gate T a b f) :
    a+b = 1 ∧ ∃ op : Op I, (∀ w, op.safe (x w) (run (x w) code) code.length) ∧
      ∀ w, op.eval (x w) (run (x w) code) = f w := by
  cases hg with
  | add hu hv =>
    obtain ⟨r,hr,he⟩ := h _ hu
    obtain ⟨s,hs,hf⟩ := h _ hv
    exact ⟨rfl,.add r s,fun _ => ⟨hr,hs⟩,fun w => congrArg₂ (· + ·) (he w) (hf w)⟩
  | sub hu hv =>
    obtain ⟨r,hr,he⟩ := h _ hu
    obtain ⟨s,hs,hf⟩ := h _ hv
    exact ⟨rfl,.sub r s,fun _ => ⟨hr,hs⟩,fun w => congrArg₂ (· - ·) (he w) (hf w)⟩
  | mul hu hv =>
    obtain ⟨r,hr,he⟩ := h _ hu
    obtain ⟨s,hs,hf⟩ := h _ hv
    exact ⟨rfl,.mul r s,fun _ => ⟨hr,hs⟩,fun w => congrArg₂ (· * ·) (he w) (hf w)⟩
  | div hu hv hn =>
    obtain ⟨r,hr,he⟩ := h _ hu
    obtain ⟨s,hs,hf⟩ := h _ hv
    exact ⟨rfl,.div r s,fun w => ⟨hr,hs,(hf w).trans_ne (hn w)⟩,
      fun w => congrArg₂ (· / ·) (he w) (hf w)⟩
  | sqrt hu hn =>
    obtain ⟨r,hr,he⟩ := h _ hu
    exact ⟨rfl,.sqrt r,fun w => ⟨hr,(hn w).trans_eq (he w).symm⟩,
      fun w => congrArg Real.sqrt (he w)⟩

def inputs (x : Ω → I → ℝ) := Set.range fun i => fun w => x w i

theorem compile_run {x : Ω → I → ℝ} {T : Set (Ω → ℝ)} {a b : ℕ}
    (h : Run (inputs x) a b T) :
    ∃ code : Code I, code.length ≤ a+b ∧ (∀ w, safe (x w) code) ∧ ∀ f ∈ T, Holds x code f := by
  induction h with
  | nil =>
    refine ⟨[],le_rfl,fun _ => trivial,?_⟩
    rintro f (⟨i,rfl⟩|⟨c,rfl⟩)
    · exact ⟨.input i,trivial,fun _ => rfl⟩
    · exact ⟨.lit c,trivial,fun _ => rfl⟩
  | step _ hg ih =>
    obtain ⟨code,hc,hs,ht⟩ := ih
    obtain ⟨ha,op,hv,he⟩ := gate_op ht hg
    refine ⟨op :: code,by rw [List.length_cons]; omega,fun w => ⟨hs w,hv w⟩,?_⟩
    rintro f (rfl|hf)
    · exact ⟨.reg 0,by simp [Ref.bound],he⟩
    exact (ht _ hf).next op
  | pad _ h₁ h₂ ih =>
    obtain ⟨code,hc,hs,ht⟩ := ih
    exact ⟨code,hc.trans (Nat.add_le_add h₁ h₂),hs,ht⟩

structure Output (I J : Type) where
  code : Code I
  refs : J → Ref I

def Output.get {J : Type} (a : Output I J) (x : I → ℝ) : J → ℝ :=
  let b := run x a.code
  fun i => (a.refs i).get x b

def Output.safe {J : Type} (a : Output I J) (x : I → ℝ) : Prop :=
  GraphPacket.safe x a.code ∧ ∀ i, (a.refs i).bound a.code.length

theorem compile {J : Type} {x : Ω → I → ℝ} {f : J → Ω → ℝ} {a b : ℕ}
    (h : FitsAll (inputs x) a b f) :
    ∃ c : Output I J, c.code.length ≤ a+b ∧
      ∀ w, c.safe (x w) ∧ ∀ i, c.get (x w) i = f i w := by
  obtain ⟨T,hr,hf⟩ := h
  obtain ⟨code,hc,hs,ht⟩ := compile_run hr
  choose refs hbound he using fun i => ht _ (hf i)
  exact ⟨⟨code,refs⟩,hc,fun w => ⟨⟨hs w,hbound⟩,fun i => he i w⟩⟩

/-- The second program may contain divisions by the square roots of entries of
the first. It is called only after all the tests succeed. -/
structure Guarded (I : Type) (m : ℕ) where
  test : Output I (Fin m)
  score : Output I Unit

variable {m : ℕ}

def Guarded.pass (c : Guarded I m) (x : I → ℝ) : Bool :=
  let z := c.test.get x
  (List.finRange m).all fun i => decide (0 < z i)

theorem Guarded.pass_iff (c : Guarded I m) (x : I → ℝ) :
    c.pass x = true ↔ ∀ i, 0 < c.test.get x i := by
  simp [Guarded.pass]

def Guarded.eval (c : Guarded I m) (x : I → ℝ) : Option ℝ :=
  if c.pass x then some (c.score.get x ()) else none

def Guarded.safe (c : Guarded I m) (x : I → ℝ) : Prop :=
  c.test.safe x ∧ (c.pass x = true → c.score.safe x)

/-- The gates are each charged once. Allow a register write and two operand
reads per gate, the m strict positivity comparisons and loop steps, a branch
and the return. Evaluation may stop before spending the entire budget. -/
def Guarded.cost (c : Guarded I m) :=
  4 * (c.test.code.length + c.score.code.length) + 8 * m + 8

theorem compile_guarded {x : Ω → I → ℝ} {z : Fin m → Ω → ℝ} {v : Ω → ℝ}
    {a b r : ℕ} (h : FitsAll (inputs x) a 0 z)
    (h' : FitsAll (inputs (fun w : {w // ∀ i, 0 < z i w} => x w.val)) b r
      (fun _ : Unit => fun w => v w.val)) :
    ∃ c : Guarded I m, c.cost ≤ 4 * (a + (b+r)) + 8*m + 8 ∧
      ∀ w, c.safe (x w) ∧
        c.eval (x w) = if ∀ i, 0 < z i w then some (v w) else none := by
  obtain ⟨t,ht,ht'⟩ := compile h
  obtain ⟨s,hs,hs'⟩ := compile h'
  let c : Guarded I m := ⟨t,s⟩
  refine ⟨c,by unfold c Guarded.cost; dsimp only; omega,?_⟩
  intro w
  have hg : c.pass (x w) = true ↔ ∀ i, 0 < z i w := by
    rw [c.pass_iff]
    exact forall_congr' fun i => by rw [show c.test = t from rfl,(ht' w).2 i]
  refine ⟨⟨(ht' w).1,fun u => (hs' ⟨w,hg.mp u⟩).1⟩,?_⟩
  rw [Guarded.eval]
  by_cases hu : ∀ i, 0 < z i w
  · rw [ite_eq_left (hg.mpr hu), ite_eq_left hu]
    exact congrArg some ((hs' ⟨w,hu⟩).2 ())
  rw [ite_eq_right (hg.not.mpr hu), ite_eq_right hu]

end GraphClustering.GraphPacket
end
