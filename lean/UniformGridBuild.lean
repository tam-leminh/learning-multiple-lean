module

public import UniformGridEnum

/-! Generating safe scalar expressions with a checked node bound.
The specification and its proof erase during code generation. -/

@[expose] public section
open Finset GraphClustering.NetFit GraphClustering.NetEval
namespace GraphClustering.UniformGrid

variable {ℓ A B : ℕ} {f g : Data ℓ → ℝ}

structure Build (f : Data ℓ → ℝ) (A : ℕ) where
  expr : Expr (Input ℓ)
  kind : basic expr
  work : expr.ops ≤ A
  value : ∀ x, expr.eval (read x) = f x
  safe : ∀ x, expr.safe (read x)

namespace Build

@[macro_inline] def mono (u : Build f A) (ha : A ≤ B) : Build f B :=
  ⟨u.expr, u.kind, u.work.trans ha, u.value, u.safe⟩

@[macro_inline] def congr (u : Build f A) (h : ∀ x, f x = g x) : Build g A :=
  ⟨u.expr,u.kind,u.work,fun x => (u.value x).trans (h x),u.safe⟩

def var (a : Input ℓ) : Build (fun x => read x a) 1 :=
  ⟨.var a,trivial,le_rfl,fun _ => rfl,fun _ => trivial⟩

def zero (ℓ : ℕ) : Build (ℓ := ℓ) (fun _ => 0) 1 :=
  ⟨.zero,trivial,le_rfl,fun _ => rfl,fun _ => trivial⟩

def one (ℓ : ℕ) : Build (ℓ := ℓ) (fun _ => 1) 1 :=
  ⟨.one,trivial,le_rfl,fun _ => rfl,fun _ => trivial⟩

@[macro_inline] def add (u : Build f A) (v : Build g B) : Build (fun x => f x + g x) (A+B+1) :=
  ⟨.add u.expr v.expr,⟨u.kind,v.kind⟩,Nat.add_le_add_right (Nat.add_le_add u.work v.work) _,
    fun x => by simp only [Expr.eval,u.value,v.value],fun x => ⟨u.safe x,v.safe x⟩⟩

@[macro_inline] def sub (u : Build f A) (v : Build g B) : Build (fun x => f x - g x) (A+B+1) :=
  ⟨.sub u.expr v.expr,⟨u.kind,v.kind⟩,Nat.add_le_add_right (Nat.add_le_add u.work v.work) _,
    fun x => by simp only [Expr.eval,u.value,v.value],fun x => ⟨u.safe x,v.safe x⟩⟩

@[macro_inline] def mul (u : Build f A) (v : Build g B) : Build (fun x => f x * g x) (A+B+1) :=
  ⟨.mul u.expr v.expr,⟨u.kind,v.kind⟩,Nat.add_le_add_right (Nat.add_le_add u.work v.work) _,
    fun x => by simp only [Expr.eval,u.value,v.value],fun x => ⟨u.safe x,v.safe x⟩⟩

@[macro_inline] def div (u : Build f A) (v : Build g B) (hg : ∀ x, 0 < g x) :
    Build (fun x => f x / g x) (A+B+1) :=
  ⟨.div u.expr v.expr,⟨u.kind,v.kind⟩,Nat.add_le_add_right (Nat.add_le_add u.work v.work) _,
    fun x => by simp only [Expr.eval,u.value,v.value],
    fun x => ⟨u.safe x,v.safe x,(hg x).trans_eq (v.value x).symm⟩⟩

def nat (ℓ : ℕ) : (k : ℕ) → Build (ℓ := ℓ) (fun _ => (k:ℝ)) (2*k+1)
  | 0 => (zero ℓ).congr fun _ => by simp
  | k+1 => (((nat ℓ k).add (one ℓ)).mono (by omega)).congr fun _ => by simp

def factorial (ℓ : ℕ) :
    (k : ℕ) → Build (ℓ := ℓ) (fun _ => (k.factorial:ℝ)) (k*(2*k+2)+1)
  | 0 => (one ℓ).congr fun _ => by simp
  | k+1 => (((nat ℓ (k+1)).mul (factorial ℓ k)).mono (by nlinarith)).congr
      fun _ => by rw [Nat.factorial_succ,Nat.cast_mul]

def powCert (u : Build f A) : (k : ℕ) → Build (fun x => f x ^ k) (k*(A+1)+1)
  | 0 => ((one ℓ).mono (by simp)).congr fun _ => by simp
  | k+1 => (((powCert u k).mul u).mono (by rw [Nat.succ_mul]; omega)).congr
      fun _ => (pow_succ ..).symm

variable {ι : Type} {F : ι → Data ℓ → ℝ}

def sumCert (u : ∀ i, Build (F i) A) : (l : List ι) →
    Build (fun x => (l.map fun i => F i x).sum) (l.length*(A+1)+1)
  | [] => ((zero ℓ).mono (by simp)).congr fun _ => by simp
  | i::l => (((u i).add (sumCert u l)).mono
      (by rw [List.length_cons,Nat.succ_mul]; omega)).congr fun _ => by simp

def prodCert (u : ∀ i, Build (F i) A) : (l : List ι) →
    Build (fun x => (l.map fun i => F i x).prod) (l.length*(A+1)+1)
  | [] => ((one ℓ).mono (by simp)).congr fun _ => by simp
  | i::l => (((u i).mul (prodCert u l)).mono
      (by rw [List.length_cons,Nat.succ_mul]; omega)).congr fun _ => by simp

def power (e : Expr (Input ℓ)) : ℕ → Expr (Input ℓ)
  | 0 => .one
  | k+1 => .mul (power e k) e

def sumTree (u : ι → Expr (Input ℓ)) : List ι → Expr (Input ℓ)
  | [] => .zero
  | i::l => .add (u i) (sumTree u l)

def prodTree (u : ι → Expr (Input ℓ)) : List ι → Expr (Input ℓ)
  | [] => .one
  | i::l => .mul (u i) (prodTree u l)

@[macro_inline] def certify (e : Expr (Input ℓ)) (h : ∃ u : Build f A, u.expr = e) :
    Build f A :=
  ⟨e, by obtain ⟨u,rfl⟩ := h; exact u.kind,
      by obtain ⟨u,rfl⟩ := h; exact u.work,
      by obtain ⟨u,rfl⟩ := h; exact u.value,
      by obtain ⟨u,rfl⟩ := h; exact u.safe⟩

@[macro_inline] def pow (u : Build f A) (k : ℕ) : Build (fun x => f x ^ k) (k*(A+1)+1) := by
  refine certify (power u.expr k) ⟨powCert u k,?_⟩
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (fun v => Expr.mul v u.expr) ih

@[macro_inline] def sumList (u : ∀ i, Build (F i) A) (l : List ι) :
    Build (fun x => (l.map fun i => F i x).sum) (l.length*(A+1)+1) := by
  refine certify (sumTree (fun i => (u i).expr) l) ⟨sumCert u l,?_⟩
  induction l with
  | nil => rfl
  | cons i l ih => exact congrArg (Expr.add (u i).expr) ih

@[macro_inline] def prodList (u : ∀ i, Build (F i) A) (l : List ι) :
    Build (fun x => (l.map fun i => F i x).prod) (l.length*(A+1)+1) := by
  refine certify (prodTree (fun i => (u i).expr) l) ⟨prodCert u l,?_⟩
  induction l with
  | nil => rfl
  | cons i l ih => exact congrArg (Expr.mul (u i).expr) ih

@[macro_inline] def sumEnum [Fintype ι] [DecidableEq ι] (l : List ι) (hs : l.Nodup)
    (he : l.toFinset = univ) {k : ℕ} (hk : l.length = k) (u : ∀ i, Build (F i) A) :
    Build (fun x => ∑ i, F i x) (k*(A+1)+1) :=
  ((sumList u l).mono (by rw [hk])).congr fun x => by rw [← List.sum_toFinset _ hs,he]

@[macro_inline] def sumFin {k : ℕ} (F : Fin k → Data ℓ → ℝ) (u : ∀ i, Build (F i) A) :
    Build (fun x => ∑ i, F i x) (k*(A+1)+1) :=
  sumEnum (List.finRange k) (List.nodup_finRange _) (List.toFinset_finRange _)
    List.length_finRange u

end Build

open scoped Classical

abbrev Check (P : Data ℓ → Prop) (A : ℕ) :=
  Build (fun x => if P x then 1 else 0) A

namespace Check

variable {P Q : Data ℓ → Prop}

@[macro_inline] def le (u : Build f A) (v : Build g B) : Check (fun x => f x ≤ g x) (A+B+3) :=
  ⟨.branch u.expr v.expr .one .zero,⟨u.kind,v.kind,trivial,trivial⟩,
    by simp only [Expr.ops]; have := u.work; have := v.work; omega,
    fun x => by simp only [Expr.eval,u.value,v.value],
    fun x => ⟨u.safe x,v.safe x,trivial,trivial⟩⟩

def change (u : Check P A) (h : ∀ x, P x ↔ Q x) : Check Q A :=
  u.congr fun x => by simp only [h]

def neg (u : Check P A) : Check (fun x => ¬P x) (1+A+1) :=
  ((Build.one ℓ).sub u).congr fun x => by by_cases hx : P x <;> simp [hx]

def both (u : Check P A) (v : Check Q B) : Check (fun x => P x ∧ Q x) (A+B+1) :=
  (u.mul v).congr fun x => by by_cases hx : P x <;> simp [hx]

def imp (u : Check P A) (v : Check Q B) : Check (fun x => P x → Q x) (A+B+5) :=
  change ((neg (both u (neg v))).mono (by omega : _ ≤ A+B+5)) fun _ => by simp

def allEnum {ι : Type} [Fintype ι] [DecidableEq ι] (l : List ι) (hs : l.Nodup)
    (he : l.toFinset = univ) {k : ℕ} (hk : l.length = k) (P : ι → Data ℓ → Prop)
    (u : ∀ i, Check (P i) A) : Check (fun x => ∀ i, P i x) (k*(A+1)+1) := by
  let b := Build.prodList (F := fun i x => if P i x then 1 else 0) u l
  refine (b.mono (by rw [hk])).congr fun x => ?_
  rw [← List.prod_toFinset _ hs,he]
  by_cases h : ∀ i, P i x
  · simp [h]
  · rw [ite_eq_right h]
    obtain ⟨i,hi⟩ := not_forall.mp h
    exact prod_eq_zero (mem_univ i) (by simp [hi])

def allFin {k : ℕ} (P : Fin k → Data ℓ → Prop) (u : ∀ i, Check (P i) A) :
    Check (fun x => ∀ i, P i x) (k*(A+1)+1) :=
  allEnum (List.finRange k) (List.nodup_finRange _) (List.toFinset_finRange _)
    List.length_finRange P u

end Check
end GraphClustering.UniformGrid
