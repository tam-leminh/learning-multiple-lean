module

public import UniformExpr
public import CycleComputeCosts

/-! Certificates for scalar expressions with separately evaluated input tables. -/

@[expose] public section
namespace GraphClustering.Uniform
open GraphClustering.Cycle.Compute
variable {I J : Type} {x : I → ℝ} {P : I → Prop} {a b : Expr I} {u v : ℝ}
  {B e d k : ℕ}

def Uses (P : I → Prop) : Expr I → Prop
  | .var i => P i
  | .add a b | .sub a b | .mul a b | .div a b => Uses P a ∧ Uses P b
  | .pow a _ => Uses P a
  | _ => True

structure Cert (x : I → ℝ) (P : I → Prop) (B e : ℕ) (a : Expr I) (u : ℝ) : Prop where
  correct : Expr.eval x a = u
  safe : Expr.safe x a
  uses : Uses P a
  work : a.cost ≤ B^e

namespace Cert

theorem mono (ha : Cert x P B e a u) (hB : 10 ≤ B) (he : e ≤ d) :
    Cert x P B d a u :=
  ⟨ha.correct,ha.safe,ha.uses,ha.work.trans (Nat.pow_le_pow_right (by omega) he)⟩

theorem congr (ha : Cert x P B e a u) (hu : u = v) :
    Cert x P B e a v := hu ▸ ha

theorem var {i : I} (hi : P i) : Cert x P B 0 (.var i) (x i) :=
  ⟨rfl,True.intro,hi,by simp [Expr.cost]⟩

theorem one : Cert x P B 0 .one 1 :=
  ⟨rfl,True.intro,True.intro,by simp [Expr.cost]⟩

theorem nat (hk : k+1 ≤ B) : Cert x P B 1 (.nat k) k :=
  ⟨rfl,True.intro,True.intro,by simpa [Expr.cost] using hk⟩

theorem weight {m : ℕ} {z : Fin (k+1)} (hB : 10 ≤ B) (hk : k+1 ≤ B) :
    Cert x P B 10 (.weight k m z) (weights k m z) := by
  refine ⟨rfl,True.intro,True.intro,?_⟩
  change (k+2)^5 ≤ _
  rw [show 10 = 2*5 by decide,pow_mul]
  exact Nat.pow_le_pow_left (by nlinarith) _


theorem add (ha : Cert x P B e a u) (hb : Cert x P B e b v) (hB : 10 ≤ B) :
    Cert x P B (e+1) (.add a b) (u + v) := by
  refine ⟨by rw [Expr.eval,ha.correct,hb.correct],⟨ha.safe,hb.safe⟩,⟨ha.uses,hb.uses⟩,?_⟩
  rw [Expr.cost]
  exact (Nat.add_le_add (Nat.add_le_add ha.work hb.work) le_rfl).trans (add_cost hB e)

theorem sub (ha : Cert x P B e a u) (hb : Cert x P B e b v) (hB : 10 ≤ B) :
    Cert x P B (e+1) (.sub a b) (u - v) := by
  refine ⟨by rw [Expr.eval,ha.correct,hb.correct],⟨ha.safe,hb.safe⟩,⟨ha.uses,hb.uses⟩,?_⟩
  rw [Expr.cost]
  exact (Nat.add_le_add (Nat.add_le_add ha.work hb.work) le_rfl).trans (add_cost hB e)

theorem mul (ha : Cert x P B e a u) (hb : Cert x P B e b v) (hB : 10 ≤ B) :
    Cert x P B (e+1) (.mul a b) (u * v) := by
  refine ⟨by rw [Expr.eval,ha.correct,hb.correct],⟨ha.safe,hb.safe⟩,⟨ha.uses,hb.uses⟩,?_⟩
  rw [Expr.cost]
  exact (Nat.add_le_add (Nat.add_le_add ha.work hb.work) le_rfl).trans (add_cost hB e)

theorem div (ha : Cert x P B e a u) (hb : Cert x P B e b v) (hB : 10 ≤ B) (hv : v ≠ 0) :
    Cert x P B (e+1) (.div a b) (u / v) := by
  refine ⟨by rw [Expr.eval,ha.correct,hb.correct],⟨ha.safe,hb.safe,by rw [hb.correct]; exact hv⟩,⟨ha.uses,hb.uses⟩,?_⟩
  rw [Expr.cost]
  exact (Nat.add_le_add (Nat.add_le_add ha.work hb.work) le_rfl).trans (add_cost hB e)

theorem sum [Fintype J] [Ordered J] {f : J → Expr I} {g : J → ℝ}
    (h : ∀ i, Cert x P B e (f i) (g i)) (hB : 10 ≤ B) (hc : Fintype.card J ≤ B^d) :
    Cert x P B (e+1+d) (.sum f) (∑ i, g i) := by
  refine ⟨by rw [Expr.eval_sum]; exact Finset.sum_congr rfl fun i _ => (h i).correct,
    (Expr.safe_sum ..).mpr fun i => (h i).safe,?_,?_⟩
  · unfold Expr.sum
    generalize Ordered.items J = l
    induction l with
    | nil => exact True.intro
    | cons i l ih => exact ⟨(h i).uses,ih⟩
  refine (Expr.cost_sum f fun i => (h i).work).trans ?_
  rw [pow_add,mul_comm (B^(e+1))]
  have hp : 1 ≤ B^d := Nat.one_le_pow _ _ (by omega)
  have ht := Nat.mul_le_mul_left (B^d) (add_cost hB e)
  rw [mul_add,mul_add,mul_one] at ht
  have hh := Nat.mul_le_mul_right (B^e+1) hc
  rw [mul_add (B^d),mul_one] at hh
  have hv := Nat.mul_le_mul_left (B^d) (show 1 ≤ B^e from Nat.one_le_pow _ _ (by omega))
  rw [mul_one] at hv
  omega

end Cert
end GraphClustering.Uniform
