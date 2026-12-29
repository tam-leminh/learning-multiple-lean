module

public import Degree

/-! Finite expressions over named real inputs. Work counts each input or
literal read and each arithmetic operation. Both arms of a conditional
are charged. A field-only certificate disallows conditionals and roots. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset Filter
namespace GraphClustering.NetEval

inductive Expr (α : Type*) where
  | var (a : α)
  | zero
  | one
  | add (u v : Expr α)
  | sub (u v : Expr α)
  | mul (u v : Expr α)
  | div (u v : Expr α)
  | sqrt (u : Expr α)
  | branch (x y u v : Expr α)

variable {α β X Y : Type*}

namespace Expr

def eval (ρ : α → ℝ) : Expr α → ℝ
  | .var a => ρ a
  | .zero => 0
  | .one => 1
  | .add u v => eval ρ u + eval ρ v
  | .sub u v => eval ρ u - eval ρ v
  | .mul u v => eval ρ u * eval ρ v
  | .div u v => eval ρ u / eval ρ v
  | .sqrt u => Real.sqrt (eval ρ u)
  | .branch x y u v => if eval ρ x ≤ eval ρ y then eval ρ u else eval ρ v

def ops : Expr α → ℕ
  | .var _ | .zero | .one => 1
  | .add u v | .sub u v | .mul u v | .div u v => u.ops + v.ops + 1
  | .sqrt u => u.ops + 1
  | .branch x y u v => x.ops + y.ops + u.ops + v.ops + 1

def field : Expr α → Prop
  | .var _ | .zero | .one => True
  | .add u v | .sub u v | .mul u v | .div u v => u.field ∧ v.field
  | .sqrt _ | .branch _ _ _ _ => False

def bind (σ : α → Expr β) : Expr α → Expr β
  | .var a => σ a
  | .zero => .zero
  | .one => .one
  | .add u v => .add (bind σ u) (bind σ v)
  | .sub u v => .sub (bind σ u) (bind σ v)
  | .mul u v => .mul (bind σ u) (bind σ v)
  | .div u v => .div (bind σ u) (bind σ v)
  | .sqrt u => .sqrt (bind σ u)
  | .branch x y u v => .branch (bind σ x) (bind σ y) (bind σ u) (bind σ v)

theorem eval_bind (σ : α → Expr β) (t : Expr α) (ρ : β → ℝ) :
    (t.bind σ).eval ρ = t.eval (fun a => (σ a).eval ρ) := by
  induction t <;> simp_all only [bind, eval]

theorem field_bind (σ : α → Expr β) (t : Expr α) (ht : t.field) (hσ : ∀ a, (σ a).field) :
    (t.bind σ).field := by
  induction t <;> simp_all [bind, field]

theorem ops_bind {σ : α → Expr β} {N : ℕ} (hσ : ∀ a, (σ a).ops ≤ N) (t : Expr α) :
    (t.bind σ).ops ≤ t.ops * (N+1) := by
  induction t with
  | var a => simpa [bind, ops] using (hσ a).trans (Nat.le_succ N)
  | _ => simp only [bind, ops, Nat.add_mul, Nat.one_mul]; omega

end Expr

/-- A single expression works simultaneously for all values of the inputs. -/
def Computes (ρ : X → α → ℝ) (f : X → ℝ) (bound : ℕ) (fieldOnly : Bool := false) : Prop :=
  ∃ t : Expr α, (fieldOnly = true → t.field) ∧ t.ops ≤ bound ∧ ∀ x, t.eval (ρ x) = f x

namespace Computes

variable {ρ : X → α → ℝ} {σ : Y → β → ℝ} {f g u v : X → ℝ}
    {A B N P : ℕ} {strict : Bool}

theorem var (ρ : X → α → ℝ) (a : α) : Computes ρ (fun x => ρ x a) 1 strict :=
  ⟨.var a,fun _ => trivial,le_rfl,fun _ => rfl⟩

theorem zero (ρ : X → α → ℝ) : Computes ρ (fun _ => 0) 1 strict :=
  ⟨.zero,fun _ => trivial,le_rfl,fun _ => rfl⟩

theorem one (ρ : X → α → ℝ) : Computes ρ (fun _ => 1) 1 strict :=
  ⟨.one,fun _ => trivial,le_rfl,fun _ => rfl⟩

theorem mono (hf : Computes ρ f A strict) (h : A ≤ B) : Computes ρ f B strict := by
  obtain ⟨t,ht,hw,he⟩ := hf
  exact ⟨t,ht,hw.trans h,he⟩

theorem congr (hf : Computes ρ f A strict) (h : ∀ x, f x = g x) :
    Computes ρ g A strict := (funext h : f = g) ▸ hf

theorem relax (hf : Computes ρ f A true) : Computes ρ f A := by
  obtain ⟨t,_,hw,he⟩ := hf
  exact ⟨t,fun h => Bool.noConfusion h,hw,he⟩

theorem add (hf : Computes ρ f A strict) (hg : Computes ρ g B strict) :
    Computes ρ (fun x => f x + g x) (A+B+1) strict := by
  obtain ⟨t,ht,hw,he⟩ := hf
  obtain ⟨t',ht',hw',he'⟩ := hg
  exact ⟨.add t t',fun h => ⟨ht h,ht' h⟩,by simp only [Expr.ops]; omega,
    fun x => by simp only [Expr.eval,he,he']⟩

theorem sub (hf : Computes ρ f A strict) (hg : Computes ρ g B strict) :
    Computes ρ (fun x => f x - g x) (A+B+1) strict := by
  obtain ⟨t,ht,hw,he⟩ := hf
  obtain ⟨t',ht',hw',he'⟩ := hg
  exact ⟨.sub t t',fun h => ⟨ht h,ht' h⟩,by simp only [Expr.ops]; omega,
    fun x => by simp only [Expr.eval,he,he']⟩

theorem mul (hf : Computes ρ f A strict) (hg : Computes ρ g B strict) :
    Computes ρ (fun x => f x * g x) (A+B+1) strict := by
  obtain ⟨t,ht,hw,he⟩ := hf
  obtain ⟨t',ht',hw',he'⟩ := hg
  exact ⟨.mul t t',fun h => ⟨ht h,ht' h⟩,by simp only [Expr.ops]; omega,
    fun x => by simp only [Expr.eval,he,he']⟩

theorem div (hf : Computes ρ f A strict) (hg : Computes ρ g B strict) :
    Computes ρ (fun x => f x / g x) (A+B+1) strict := by
  obtain ⟨t,ht,hw,he⟩ := hf
  obtain ⟨t',ht',hw',he'⟩ := hg
  exact ⟨.div t t',fun h => ⟨ht h,ht' h⟩,by simp only [Expr.ops]; omega,
    fun x => by simp only [Expr.eval,he,he']⟩

theorem sqrt (hf : Computes ρ f A strict) :
    Computes ρ (fun x => Real.sqrt (f x)) (A+1) := by
  obtain ⟨t,_,hw,he⟩ := hf
  exact ⟨.sqrt t,fun h => Bool.noConfusion h,Nat.add_le_add_right hw _,
    fun x => by simp only [Expr.eval,he]⟩

theorem branch (hf : Computes ρ f A) (hg : Computes ρ g B)
    (hu : Computes ρ u N) (hv : Computes ρ v P) :
    Computes ρ (fun x => if f x ≤ g x then u x else v x) (A+B+N+P+1) := by
  obtain ⟨t,_,ht,he⟩ := hf
  obtain ⟨s,_,hs,he'⟩ := hg
  obtain ⟨a,_,ha,ha'⟩ := hu
  obtain ⟨b,_,hb,hb'⟩ := hv
  exact ⟨.branch t s a b, fun h => Bool.noConfusion h, by simp only [Expr.ops]; omega,
    fun x => by simp only [Expr.eval,he,he',ha',hb']⟩

theorem comp {φ : X → Y} {F : Y → ℝ}
    (hF : Computes σ F A strict) (hφ : ∀ b, Computes ρ (fun x => σ (φ x) b) B strict) :
    Computes ρ (fun x => F (φ x)) (A*(B+1)) strict := by
  obtain ⟨t,ht,hw,he⟩ := hF
  choose w hw' using hφ
  refine ⟨t.bind w, fun h => t.field_bind w (ht h) (fun b => (hw' b).1 h),
    (Expr.ops_bind (fun b => (hw' b).2.1) _).trans (Nat.mul_le_mul_right _ hw), ?_⟩
  intro x
  refine Eq.trans ?_ (he (φ x))
  rw [Expr.eval_bind, show (fun b => (w b).eval (ρ x)) = σ (φ x) from
    funext (fun b => (hw' b).2.2 x)]


theorem nat (ρ : X → α → ℝ) (k : ℕ) : Computes ρ (fun _ => (k:ℝ)) (2*k+1) strict := by
  induction k with
  | zero => simpa using zero (strict := strict) ρ
  | succ k ih => simpa [Nat.mul_add, Nat.add_assoc] using ih.add (one ρ)

theorem factorial (ρ : X → α → ℝ) (k : ℕ) :
    Computes ρ (fun _ => (k.factorial:ℝ)) (k*(2*k+2)+1) strict := by
  induction k with
  | zero => simpa using one (strict := strict) ρ
  | succ k ih =>
    refine (((nat ρ (k+1)).mul ih).mono ?_).congr (fun _ => ?_)
    · nlinarith
    · rw [Nat.factorial_succ, Nat.cast_mul]

theorem pow (hf : Computes ρ f A strict) (k : ℕ) :
    Computes ρ (fun x => f x ^ k) (k*(A+1)+1) strict := by
  induction k with
  | zero => simpa using one (strict := strict) ρ
  | succ k ih =>
    refine ((ih.mul hf).mono ?_).congr (fun _ => ?_)
    · rw [Nat.add_mul, Nat.one_mul]
      omega
    · rw [pow_succ]

theorem sum {ι : Type*} (s : Finset ι) (F : X → ι → ℝ)
    (hF : ∀ i ∈ s, Computes ρ (fun x => F x i) A strict) :
    Computes ρ (fun x => ∑ i ∈ s, F x i) (s.card*(A+1)+1) strict := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero (strict := strict) ρ
  | @insert i s hi ih =>
    have h := (hF i (mem_insert_self ..)).add
      (ih fun j hj => hF j (mem_insert_of_mem hj))
    refine (h.mono ?_).congr (fun _ => ?_)
    · rw [card_insert_of_notMem hi, Nat.add_mul, Nat.one_mul]
      omega
    · rw [sum_insert hi]

theorem sum_fin {k : ℕ} (F : X → Fin k → ℝ)
    (hF : ∀ i, Computes ρ (fun x => F x i) A strict) :
    Computes ρ (fun x => ∑ i, F x i) (k*(A+1)+1) strict := by
  simpa only [card_univ, Fintype.card_fin] using sum univ F (fun i _ => hF i)

theorem sum_range (k : ℕ) (F : X → ℕ → ℝ)
    (hF : ∀ i < k, Computes ρ (fun x => F x i) A strict) :
    Computes ρ (fun x => ∑ i ∈ range k, F x i) (k*(A+1)+1) strict := by
  simpa only [card_range] using sum (range k) F (fun i hi => hF i (mem_range.mp hi))

end Computes

end GraphClustering.NetEval
end
