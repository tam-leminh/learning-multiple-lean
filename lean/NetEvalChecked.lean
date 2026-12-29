module

public import NetEvalExpr

/-! Certificates that also check each denominator inside the expression.
The expression evaluates to the stated function on all inputs in Lean's
total arithmetic. On the indicated domain every divisor is positive. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset Filter
namespace GraphClustering.NetEval


variable {α X : Type*}

/-- Local preconditions on every arithmetic node, even inside the arms
of a comparison. Inputs and literals impose no condition. -/
def Expr.safe (ρ : α → ℝ) : Expr α → Prop
  | .var _ | .zero | .one => True
  | .add u v | .sub u v | .mul u v => u.safe ρ ∧ v.safe ρ
  | .div u v => u.safe ρ ∧ v.safe ρ ∧ 0 < v.eval ρ
  | .sqrt u => u.safe ρ ∧ 0 ≤ u.eval ρ
  | .branch x y u v => x.safe ρ ∧ y.safe ρ ∧ u.safe ρ ∧ v.safe ρ

def Checked (ρ : X → α → ℝ) (domain : X → Prop) (f : X → ℝ) (bound : ℕ) : Prop :=
  ∃ t : Expr α, t.field ∧ t.ops ≤ bound ∧ (∀ x, t.eval (ρ x) = f x) ∧
    ∀ x, domain x → t.safe (ρ x)

namespace Checked

variable {ρ : X → α → ℝ} {P Q : X → Prop} {f g : X → ℝ} {A B : ℕ}

theorem computes (hf : Checked ρ P f A) : Computes ρ f A true := by
  obtain ⟨t,ht,hw,he,_⟩ := hf
  exact ⟨t,fun _ => ht,hw,he⟩

theorem restrict (hf : Checked ρ P f A) (h : ∀ x, Q x → P x) :
    Checked ρ Q f A := by
  obtain ⟨t,ht,hw,he,hs⟩ := hf
  exact ⟨t,ht,hw,he,fun x hx => hs x (h x hx)⟩

theorem var (ρ : X → α → ℝ) (a : α) : Checked ρ P (fun x => ρ x a) 1 :=
  ⟨.var a,trivial,le_rfl,fun _ => rfl,fun _ _ => trivial⟩

theorem zero (ρ : X → α → ℝ) : Checked ρ P (fun _ => 0) 1 :=
  ⟨.zero,trivial,le_rfl,fun _ => rfl,fun _ _ => trivial⟩

theorem one (ρ : X → α → ℝ) : Checked ρ P (fun _ => 1) 1 :=
  ⟨.one,trivial,le_rfl,fun _ => rfl,fun _ _ => trivial⟩

theorem mono (hf : Checked ρ P f A) (h : A ≤ B) : Checked ρ P f B := by
  obtain ⟨t,ht,hw,he,hs⟩ := hf
  exact ⟨t,ht,hw.trans h,he,hs⟩

theorem congr (hf : Checked ρ P f A) (h : ∀ x, f x = g x) :
    Checked ρ P g A := (funext h : f = g) ▸ hf

theorem add (hf : Checked ρ P f A) (hg : Checked ρ P g B) :
    Checked ρ P (fun x => f x + g x) (A+B+1) := by
  obtain ⟨t,ht,hw,he,hs⟩ := hf
  obtain ⟨t',ht',hw',he',hs'⟩ := hg
  exact ⟨.add t t',⟨ht,ht'⟩,by simp only [Expr.ops]; omega,
    fun x => by simp only [Expr.eval,he,he'], fun x hx => ⟨hs x hx, hs' x hx⟩⟩

theorem sub (hf : Checked ρ P f A) (hg : Checked ρ P g B) :
    Checked ρ P (fun x => f x - g x) (A+B+1) := by
  obtain ⟨t,ht,hw,he,hs⟩ := hf
  obtain ⟨t',ht',hw',he',hs'⟩ := hg
  exact ⟨.sub t t',⟨ht,ht'⟩,by simp only [Expr.ops]; omega,
    fun x => by simp only [Expr.eval,he,he'], fun x hx => ⟨hs x hx, hs' x hx⟩⟩

theorem mul (hf : Checked ρ P f A) (hg : Checked ρ P g B) :
    Checked ρ P (fun x => f x * g x) (A+B+1) := by
  obtain ⟨t,ht,hw,he,hs⟩ := hf
  obtain ⟨t',ht',hw',he',hs'⟩ := hg
  exact ⟨.mul t t',⟨ht,ht'⟩,by simp only [Expr.ops]; omega,
    fun x => by simp only [Expr.eval,he,he'], fun x hx => ⟨hs x hx, hs' x hx⟩⟩

theorem div (hf : Checked ρ P f A) (hg : Checked ρ P g B) (hp : ∀ x, P x → 0 < g x) :
    Checked ρ P (fun x => f x / g x) (A+B+1) := by
  obtain ⟨t,ht,hw,he,hs⟩ := hf
  obtain ⟨t',ht',hw',he',hs'⟩ := hg
  exact ⟨.div t t',⟨ht,ht'⟩,by simp only [Expr.ops]; omega,
    fun x => by simp only [Expr.eval,he,he'], fun x hx =>
      ⟨hs x hx, hs' x hx, (hp x hx).trans_eq (he' x).symm⟩⟩

theorem nat (ρ : X → α → ℝ) (k : ℕ) : Checked ρ P (fun _ => (k:ℝ)) (2*k+1) := by
  induction k with
  | zero => simpa using zero (P := P) ρ
  | succ k ih => simpa [Nat.mul_add, Nat.add_assoc] using ih.add (one ρ)

theorem factorial (ρ : X → α → ℝ) (k : ℕ) :
    Checked ρ P (fun _ => (k.factorial:ℝ)) (k*(2*k+2)+1) := by
  induction k with
  | zero => simpa using one (P := P) ρ
  | succ k ih =>
    refine (((nat ρ (k+1)).mul ih).mono ?_).congr (fun _ => ?_)
    · nlinarith
    · rw [Nat.factorial_succ, Nat.cast_mul]

theorem pow (hf : Checked ρ P f A) (k : ℕ) :
    Checked ρ P (fun x => f x ^ k) (k*(A+1)+1) := by
  induction k with
  | zero => simpa using one (P := P) ρ
  | succ k ih =>
    refine ((ih.mul hf).mono ?_).congr (fun _ => ?_)
    · rw [Nat.add_mul, Nat.one_mul]
      omega
    · rw [pow_succ]

theorem sum {ι : Type*} (s : Finset ι) (F : X → ι → ℝ)
    (hF : ∀ i ∈ s, Checked ρ P (fun x => F x i) A) :
    Checked ρ P (fun x => ∑ i ∈ s, F x i) (s.card*(A+1)+1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero (P := P) ρ
  | @insert i s hi ih =>
    have h := (hF i (mem_insert_self ..)).add
      (ih fun j hj => hF j (mem_insert_of_mem hj))
    refine (h.mono ?_).congr (fun _ => ?_)
    · rw [card_insert_of_notMem hi, Nat.add_mul, Nat.one_mul]
      omega
    · rw [sum_insert hi]

theorem sum_fin {k : ℕ} (F : X → Fin k → ℝ)
    (hF : ∀ i, Checked ρ P (fun x => F x i) A) :
    Checked ρ P (fun x => ∑ i, F x i) (k*(A+1)+1) := by
  simpa only [card_univ, Fintype.card_fin] using sum univ F (fun i _ => hF i)

theorem sum_range (k : ℕ) (F : X → ℕ → ℝ)
    (hF : ∀ i < k, Checked ρ P (fun x => F x i) A) :
    Checked ρ P (fun x => ∑ i ∈ range k, F x i) (k*(A+1)+1) := by
  simpa only [card_range] using sum (range k) F (fun i hi => hF i (mem_range.mp hi))

end Checked

end GraphClustering.NetEval
end
