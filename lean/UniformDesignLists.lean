module

public import UniformDesign
public import UniformCandidate

/-! Candidate lists with a finite input for the class. The same recursion
carries the output, the arithmetic charge and the domain condition. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
namespace GraphClustering.UniformDesign

structure Result (α : Type) where
  value : α
  safe : Prop
  work : ℕ

namespace Lists

open Degree Inference CandidateNet UniformCandidate
open CandidateNet.Work (Args Packet)
open UniformTrial (Input safeLoad)
variable {ℓ n : ℕ}

structure Tuning where
  bound : ℝ
  radius : ℝ
  separation : ℝ

def tuning [NeZero ℓ] {F : Classes ℓ} {B : ℝ} (S : Setup F B) : Tuning :=
  ⟨B,S.radius,S.separation⟩

variable (w : Constants) (c : UniformCandidate.Program ℓ n) (B : ℝ)

def source (g : Cube.Given) (x : Args ℓ) (a : Row ℓ) : Input ℓ → ℝ
  | .rawR _ => 0
  | .t => if g 0 then x.info.interaction else load w B x.fit (a .t)
  | i => load w B x.fit (a i)

theorem source_eq (F : Classes ℓ) (g : Cube.Given) (x : Args ℓ) (a : Row ℓ) :
    source (constants F) B g x a = registers F B g x a := by
  funext i
  cases i <;> rfl

def check (x : Args ℓ) (a : Row ℓ) : Option (Packet ℓ) :=
  let v := source w B c.flags x a
  if c.guard x v then if c.last x v then some (packet v) else none else none

def domain (x : Args ℓ) (a : Row ℓ) : Prop :=
  let v := source w B c.flags x a
  (∀ j, safeLoad x.fit (a j)) ∧
    UniformTrial.safeTests v (UniformTrial.tests ℓ) ∧
    (moment ℓ).safe v ∧ (UniformTrial.cov ℓ).safe v ∧
    (c.guard x v = true → c.flags 1 = true →
      0 < x.info.strength^2 ∧ c.strength.safe (v ∘ slot))

def visit (x : Args ℓ) : Result (List (Packet ℓ)) :=
  let xs := c.rows.filterMap (check w c B x)
  let ys := Work.select c.sep (x.D*x.s) xs
  ⟨ys, (∀ a ∈ c.rows, domain w c B x a) ∧
    ∀ e f : Triple ℓ, c.sep.safe (Work.pairEnv (x.D*x.s,e,f)),
    c.filterCost + Work.selectWork c.sep (x.D*x.s) xs + ys.length * (2*ℓ+8) + 16⟩

def scan : ℕ → Args ℓ → Result (List (List (Packet ℓ)))
  | 0, _ => ⟨[],True,1⟩
  | k+1, x =>
    let next := x.halve
    let step := visit w c B next
    let rest := scan k next
    ⟨step.value :: rest.value, (0:ℝ) < 2 ∧ step.safe ∧ rest.safe, step.work + rest.work + 12⟩

def evaluate (t : Tuning) (a : CandidateNet.Info) (η : Param ℓ) :=
  let q := scan w c t.bound (Uniform.Horizon.run n) ⟨η,a,t.radius,t.separation,1⟩
  Result.mk q.value ((Uniform.Horizon.program n).safe Uniform.Horizon.design ∧ q.safe)
    (2 * (Uniform.Horizon.program n).ops + 8 + q.work)

theorem visit_eq (F : Classes ℓ) (x : Args ℓ) :
    visit (constants F) c B x =
      ⟨c.visit F B x, c.visitSafe F B x, c.visitCost F B x⟩ := by
  have h : check (constants F) c B x = c.check F B x := by
    funext a
    unfold check
    rw [source_eq]
    rfl
  have h' : domain (constants F) c B x = c.checkSafe F B x := by
    funext a
    unfold domain
    rw [source_eq]
    rfl
  unfold visit
  rw [h,h']
  rfl

theorem scan_eq (F : Classes ℓ) (k : ℕ) (x : Args ℓ) :
    scan (constants F) c B k x =
      ⟨c.loop F B k x, c.loopSafe F B k x, c.loopCost F B k x⟩ := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [scan,visit_eq,ih,Program.loop,Program.loopSafe,Program.loopCost]

theorem evaluate_eq [NeZero ℓ] {F : Classes ℓ} {b : ℝ} (S : Setup F b)
    (a : CandidateNet.Info) (η : Param ℓ) :
    evaluate (constants F) c (tuning S) a η =
      ⟨c.run S a η, c.Safe S a η, c.work S a η⟩ := by
  unfold evaluate
  rw [scan_eq]
  rfl

end Lists
end GraphClustering.UniformDesign
end
