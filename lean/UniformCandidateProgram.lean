module

public import UniformCandidateEnergyCost
public import UniformCandidateRegisters
public import UniformCandidateSeparation
public import UniformEnumeration
public import UniformHorizon
public import GraphSweepOrder

/-! A candidate generator using natural size parameters and the three
information flags. The class constants enter only when the program runs.
A rejected candidate never invokes the potentially singular strength test. -/

@[expose] public section
namespace GraphClustering.UniformCandidate

open Degree CandidateNet Inference Cube NetEval
open CandidateNet.Work (Args Packet)
open UniformTrial (prepare load safeLoad)

variable {ℓ n : ℕ}

structure Program (ℓ n : ℕ) where
  flags : Given
  rows : List (Row ℓ)
  strength : Expr (Slot ℓ)
  sep : PairCode ℓ

def generate (ℓ n : ℕ) (g : Given) : Program ℓ n :=
  ⟨g,(Uniform.indices ℓ n).map prepare,Energy.generate ℓ n,separation ℓ⟩

namespace Program

noncomputable section

variable (c : Program ℓ n) (F : Classes ℓ) (B : ℝ)

def guard (x : Args ℓ) (v : UniformTrial.Input ℓ → ℝ) : Bool :=
  (UniformTrial.tests ℓ).all (fun a => decide (a.1.eval v ≤ a.2.eval v)) &&
    (if c.flags 1 then decide (0 < x.info.strength) else true) &&
    (if c.flags 2 then decide (|(moment ℓ).eval v - x.info.moment| ≤ x.M * x.s^2)
      else true)

def last (x : Args ℓ) (v : UniformTrial.Input ℓ → ℝ) : Bool :=
  if c.flags 1 then
    decide (|c.strength.eval (v ∘ slot) - 1 / x.info.strength^2| ≤ x.M * x.s^2)
  else true

def check (x : Args ℓ) (a : Row ℓ) : Option (Packet ℓ) :=
  let v := registers F B c.flags x a
  if c.guard x v then if c.last x v then some (packet v) else none else none

def checkSafe (x : Args ℓ) (a : Row ℓ) : Prop :=
  let v := registers F B c.flags x a
  (∀ j, safeLoad x.fit (a j)) ∧
    UniformTrial.safeTests v (UniformTrial.tests ℓ) ∧
    (moment ℓ).safe v ∧ (UniformTrial.cov ℓ).safe v ∧
    (c.guard x v = true → c.flags 1 = true →
      0 < x.info.strength^2 ∧ c.strength.safe (v ∘ slot))

def kept (x : Args ℓ) := c.rows.filterMap (c.check F B x)

def visit (x : Args ℓ) := Work.select c.sep (x.D*x.s) (c.kept F B x)

def visitSafe (x : Args ℓ) : Prop :=
  (∀ a ∈ c.rows, c.checkSafe F B x a) ∧
  ∀ e f : Triple ℓ, c.sep.safe (Work.pairEnv (x.D*x.s,e,f))

def loop : ℕ → Args ℓ → List (List (Packet ℓ))
  | 0, _ => []
  | k+1, x => c.visit F B x.halve :: loop k x.halve

def loopSafe : ℕ → Args ℓ → Prop
  | 0, _ => True
  | k+1, x => (0:ℝ) < 2 ∧ c.visitSafe F B x.halve ∧ loopSafe k x.halve

end

noncomputable section
variable {B : ℝ} {F : Classes ℓ} [NeZero ℓ] (c : Program ℓ n) (S : Setup F B) (a : CandidateNet.Info) (η : Param ℓ)

def run := c.loop F B (Uniform.Horizon.run n) ⟨η,a,S.radius,S.separation,1⟩

def Safe : Prop :=
  (Uniform.Horizon.program n).safe Uniform.Horizon.design ∧
  c.loopSafe F B (Uniform.Horizon.run n) ⟨η,a,S.radius,S.separation,1⟩

end
end Program
end GraphClustering.UniformCandidate
