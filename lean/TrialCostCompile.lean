module

public import TrialCostRun

/-! Concrete instruction lists for the trial computation. Every operand refers to an input, a literal or a register from an earlier instruction. -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace GraphClustering.TrialCost

variable {X : Type} {S T U V : Set (X → ℝ)} {a b c d : ℕ}
  {f g h i : X → ℝ}
variable {I : Type}
open GraphPacket (Ref Bank push)


structure Command (I : Type) where
  op : Instr
  u : Ref I
  v : Ref I
  w : Ref I
  z : Ref I

def Command.valid (c : Command I) (k : ℕ) : Prop :=
  c.u.bound k ∧ c.v.bound k ∧ c.w.bound k ∧ c.z.bound k

def Command.eval (c : Command I) (x : I → ℝ) (b : Bank) :=
  c.op.eval (c.u.get x b) (c.v.get x b) (c.w.get x b) (c.z.get x b)

def run (x : I → ℝ) : List (Command I) → Bank
  | [] => fun _ => 0
  | c :: code =>
    let b := run x code
    push b (c.eval x b)

def valid : List (Command I) → Prop
  | [] => True
  | c :: code => valid code ∧ c.valid code.length

def Holds (x : X → I → ℝ) (code : List (Command I)) (f : X → ℝ) : Prop :=
  ∃ r : Ref I, r.bound code.length ∧ ∀ w, r.get (x w) (run (x w) code) = f w

theorem Holds.next {x : X → I → ℝ} {code : List (Command I)}
    (h : Holds x code f) (op : Command I) : Holds x (op :: code) f := by
  obtain ⟨r,hr,he⟩ := h
  refine ⟨r.next,?_,?_⟩
  · cases r <;> simp [GraphPacket.Ref.next,GraphPacket.Ref.bound] at hr ⊢
    exact hr
  · intro w
    cases r <;> exact he w

theorem compile_run {x : X → I → ℝ} (h : Run (GraphPacket.inputs x) a T) :
    ∃ code : List (Command I), code.length ≤ a ∧ valid code ∧ ∀ f ∈ T, Holds x code f := by
  induction h with
  | nil =>
    refine ⟨[],le_rfl,trivial,?_⟩
    rintro f (⟨i,rfl⟩|⟨c,rfl⟩)
    · exact ⟨.input i,trivial,fun _ => rfl⟩
    · exact ⟨.lit c,trivial,fun _ => rfl⟩
  | step _ op hf hg hh hi ih =>
    obtain ⟨code,hc,hs,ht⟩ := ih
    obtain ⟨u,hu,eu⟩ := ht _ hf
    obtain ⟨v,hv,ev⟩ := ht _ hg
    obtain ⟨w,hw,ew⟩ := ht _ hh
    obtain ⟨z,hz,ez⟩ := ht _ hi
    let cmd : Command I := ⟨op,u,v,w,z⟩
    refine ⟨cmd :: code, Nat.succ_le_succ hc, ⟨hs,hu,hv,hw,hz⟩,?_⟩
    rintro f (rfl|hf)
    · refine ⟨.reg 0,by simp [GraphPacket.Ref.bound],fun b => ?_⟩
      change cmd.eval (x b) (run (x b) code) = _
      simp only [cmd,Command.eval,eu,ev,ew,ez]
    exact (ht _ hf).next cmd
  | pad _ h ih =>
    obtain ⟨code,hc,hs,ht⟩ := ih
    exact ⟨code,hc.trans h,hs,ht⟩

structure Circuit (I : Type) where
  code : List (Command I)
  out : Ref I
  wellFormed : valid code ∧ out.bound code.length

def Circuit.eval (c : Circuit I) (x : I → ℝ) := c.out.get x (run x c.code)

/-- Each command uses at most four reads, a guard, a branch, one arithmetic
operation or square root and a write. Also charge the output read. -/
def Circuit.cost (c : Circuit I) := 8*c.code.length+1

theorem compile {x : X → I → ℝ} (h : Can (GraphPacket.inputs x) a f) :
    ∃ c : Circuit I, c.cost ≤ 8*a+1 ∧ ∀ w, c.eval (x w) = f w := by
  obtain ⟨T,ht,hf⟩ := h
  obtain ⟨code,hc,hs,hm⟩ := compile_run ht
  obtain ⟨r,hr,he⟩ := hm f hf
  exact ⟨⟨code,r,hs,hr⟩,Nat.add_le_add_right (Nat.mul_le_mul_left 8 hc) 1,he⟩

end GraphClustering.TrialCost
end
