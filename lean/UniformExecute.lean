module

public import UniformCert
public import UniformWeightsSweep

/-! Interpreting interpolation calls by the row program and charging for
each occurrence of an input subroutine. -/

@[expose] public section
namespace GraphClustering.Uniform
open GraphClustering.Cycle.Compute

variable {I : Type} {x : I → ℝ} {P : I → Prop} {a : Expr I} {u : ℝ} {B e : ℕ}

namespace Interpolation

noncomputable def value (r m : ℕ) (z : Fin (r+1)) : ℝ :=
  if h : m < r+1 then (generate z).foldl step 0 ⟨m,h⟩ else 0

theorem value_eq (r m : ℕ) (z : Fin (r+1)) : value r m z = weights r m z := by
  rw [value]
  split
  next h => exact generate_correct z ⟨m,h⟩
  next h => simp [weights,h]

end Interpolation

namespace Expr

noncomputable def execute (x : I → ℝ) : Expr I → ℝ
  | .var i => x i
  | .one => 1
  | .nat n => n
  | .add a b => execute x a + execute x b
  | .sub a b => execute x a - execute x b
  | .mul a b => execute x a * execute x b
  | .div a b => execute x a / execute x b
  | .pow a k => execute x a ^ k
  | .weight r m z => Interpolation.value r m z

def charge (c : I → ℕ) : Expr I → ℕ
  | .var i => c i
  | .one => 1
  | .nat n => n+1
  | .add a b | .sub a b | .mul a b | .div a b => charge c a + charge c b + 1
  | .pow a k => charge c a + k + 1
  | .weight _ _ z => Interpolation.work (Interpolation.generate z)

theorem execute_eq (x : I → ℝ) (a : Expr I) : execute x a = eval x a := by
  induction a <;> simp [execute,eval,Interpolation.value_eq, *]

theorem charge_le {c : I → ℕ} {L : ℕ} (hL : 1 ≤ L) (hc : ∀ i, P i → c i ≤ L)
    (hu : Uses P a) : charge c a ≤ L * cost a := by
  induction a with
  | var i => simpa [charge,cost] using hc i hu
  | one => simpa [charge,cost] using hL
  | nat n => exact Nat.le_mul_of_pos_left _ hL
  | weight r m z =>
    exact (Interpolation.generate_cost z).trans (Nat.le_mul_of_pos_left _ hL)
  | pow a k ih =>
    simp only [charge,cost,mul_add,mul_one]
    exact Nat.add_le_add (Nat.add_le_add (ih hu) (Nat.le_mul_of_pos_left _ hL)) hL
  | add a b ia ib | sub a b ia ib | mul a b ia ib | div a b ia ib =>
    simp only [charge,cost,mul_add,mul_one]
    exact Nat.add_le_add (Nat.add_le_add (ia hu.1) (ib hu.2)) hL

end Expr

theorem Uses.imp {Q : I → Prop} (h : Uses P a) (hp : ∀ i, P i → Q i) : Uses Q a := by
  induction a with
  | var i => exact hp i h
  | one | nat _ | weight _ _ _ => exact True.intro
  | pow _ _ ih => exact ih h
  | add _ _ ia ib | sub _ _ ia ib | mul _ _ ia ib | div _ _ ia ib =>
    exact ⟨ia h.1,ib h.2⟩

end GraphClustering.Uniform
