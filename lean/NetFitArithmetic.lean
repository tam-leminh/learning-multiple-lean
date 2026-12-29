module

public import NetEvalChecked
public import DegreeFit

/-! Arithmetic with comparisons. A certificate checks the cost, positivity
of every denominator even in unselected branches, and agreement on
all inputs. No square root or transcendental instruction is used. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset Filter
namespace GraphClustering.NetFit

open NetEval

variable {X α : Type*}

def basic : Expr α → Prop
  | .var _ | .zero | .one => True
  | .add x y | .sub x y | .mul x y | .div x y => basic x ∧ basic y
  | .sqrt _ => False
  | .branch x y u v => basic x ∧ basic y ∧ basic u ∧ basic v

theorem basic_of_field {t : Expr α} (h : t.field) : basic t := by
  induction t <;> simp_all [basic, Expr.field]

def Runs (ρ : X → α → ℝ) (f : X → ℝ) (bound : ℕ) : Prop :=
  ∃ t : Expr α, basic t ∧ t.ops ≤ bound ∧ (∀ x, t.eval (ρ x) = f x) ∧ ∀ x, t.safe (ρ x)

variable {ρ : X → α → ℝ} {f g : X → ℝ} {A B : ℕ}

namespace Runs

theorem checked (h : Checked ρ (fun _ => True) f A) : Runs ρ f A := by
  obtain ⟨t,ht,hw,he,hs⟩ := h
  exact ⟨t,basic_of_field ht,hw,he,fun x => hs x trivial⟩

theorem computes (hf : Runs ρ f A) : Computes ρ f A := by
  obtain ⟨t,_,hw,he,_⟩ := hf
  exact ⟨t,fun h => Bool.noConfusion h,hw,he⟩

theorem mono (hf : Runs ρ f A) (h : A ≤ B) : Runs ρ f B := by
  obtain ⟨t,ht,hw,he,hs⟩ := hf
  exact ⟨t,ht,hw.trans h,he,hs⟩

theorem congr (hf : Runs ρ f A) (h : ∀ x, f x = g x) :
    Runs ρ g A := (funext h : f = g) ▸ hf

theorem mul (hf : Runs ρ f A) (hg : Runs ρ g B) : Runs ρ (fun x => f x * g x) (A+B+1) := by
  obtain ⟨t,ht,hw,he,hs⟩ := hf
  obtain ⟨t',ht',hw',he',hs'⟩ := hg
  exact ⟨.mul t t',⟨ht,ht'⟩,by simp only [Expr.ops]; omega,
    fun x => by simp only [Expr.eval,he,he'], fun x => ⟨hs x, hs' x⟩⟩

theorem sub (hf : Runs ρ f A) (hg : Runs ρ g B) : Runs ρ (fun x => f x - g x) (A+B+1) := by
  obtain ⟨t,ht,hw,he,hs⟩ := hf
  obtain ⟨t',ht',hw',he',hs'⟩ := hg
  exact ⟨.sub t t',⟨ht,ht'⟩,by simp only [Expr.ops]; omega,
    fun x => by simp only [Expr.eval,he,he'], fun x => ⟨hs x, hs' x⟩⟩

theorem add (hf : Runs ρ f A) (hg : Runs ρ g B) : Runs ρ (fun x => f x + g x) (A+B+1) := by
  obtain ⟨t,ht,hw,he,hs⟩ := hf
  obtain ⟨t',ht',hw',he',hs'⟩ := hg
  exact ⟨.add t t',⟨ht,ht'⟩,by simp only [Expr.ops]; omega,
    fun x => by simp only [Expr.eval,he,he'], fun x => ⟨hs x, hs' x⟩⟩

theorem sum {ι : Type*} (s : Finset ι) (F : X → ι → ℝ)
    (hF : ∀ i ∈ s, Runs ρ (fun x => F x i) A) :
    Runs ρ (fun x => ∑ i ∈ s, F x i) (s.card*(A+1)+1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using checked (Checked.zero ρ)
  | @insert i s hi ih =>
    have h := (hF i (mem_insert_self ..)).add
      (ih fun j hj => hF j (mem_insert_of_mem hj))
    refine (h.mono ?_).congr (fun _ => ?_)
    · rw [card_insert_of_notMem hi, Nat.add_mul, Nat.one_mul]
      omega
    · rw [sum_insert hi]

theorem prod {ι : Type*} (s : Finset ι) (F : X → ι → ℝ)
    (hF : ∀ i ∈ s, Runs ρ (fun x => F x i) A) :
    Runs ρ (fun x => ∏ i ∈ s, F x i) (s.card*(A+1)+1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using checked (Checked.one ρ)
  | @insert i s hi ih =>
    have h := (hF i (mem_insert_self ..)).mul
      (ih fun j hj => hF j (mem_insert_of_mem hj))
    refine (h.mono ?_).congr (fun _ => ?_)
    · rw [card_insert_of_notMem hi, Nat.add_mul, Nat.one_mul]
      omega
    · rw [prod_insert hi]

theorem measurable [MeasurableSpace X] (hf : Runs ρ f A)
    (hρ : ∀ a, Measurable fun x => ρ x a) : Measurable f := by
  obtain ⟨t,hb,hw,he,hs⟩ := hf
  rw [← funext he]
  clear he hb hw hs
  induction t with
  | var a => exact hρ a
  | zero | one => exact measurable_const
  | add _ _ hi hj => exact hi.add hj
  | sub _ _ hi hj => exact hi.sub hj
  | mul _ _ hi hj => exact hi.mul hj
  | div _ _ hi hj => exact hi.div hj
  | sqrt _ hi => exact Real.continuous_sqrt.measurable.comp hi
  | branch _ _ _ _ hi hj hu hv => exact Measurable.ite (measurableSet_le hi hj) hu hv

end Runs

open scoped Classical

def Test (ρ : X → α → ℝ) (P : X → Prop) (bound : ℕ) : Prop :=
  Runs ρ (fun x => if P x then 1 else 0) bound

namespace Test

variable {P Q : X → Prop}

theorem mono (h : Test ρ P A) (hAB : A ≤ B) : Test ρ P B := Runs.mono h hAB

theorem congr (h : Test ρ P A) (hPQ : ∀ x, P x ↔ Q x) : Test ρ Q A :=
  (funext fun x => propext (hPQ x) : P = Q) ▸ h

theorem le (hf : Runs ρ f A) (hg : Runs ρ g B) :
    Test ρ (fun x => f x ≤ g x) (A + B + 3) := by
  obtain ⟨t,ht,hw,he,hs⟩ := hf
  obtain ⟨t',ht',hw',he',hs'⟩ := hg
  exact ⟨.branch t t' .one .zero, ⟨ht,ht',trivial,trivial⟩, by simp only [Expr.ops]; omega,
    fun x => by simp only [Expr.eval,he,he'], fun x => ⟨hs x, hs' x,trivial,trivial⟩⟩

theorem not (h : Test ρ P A) : Test ρ (fun x => ¬ P x) (1 + A + 1) := by
  exact ((Runs.checked (Checked.one ρ)).sub h).congr
    (fun x => by by_cases hx : P x <;> simp [hx])

theorem and (h : Test ρ P A) (k : Test ρ Q B) :
    Test ρ (fun x => P x ∧ Q x) (A + B + 1) := by
  exact (Runs.mul h k).congr (fun x => by by_cases hx : P x <;> simp [hx])

theorem imp (h : Test ρ P A) (k : Test ρ Q B) :
    Test ρ (fun x => P x → Q x) (A + B + 5) := by
  exact ((h.and k.not).not.mono (by omega : _ ≤ A + B + 5)).congr
    (fun _ => by simp)

theorem all {ι : Type*} [Fintype ι] (F : X → ι → Prop)
    (hF : ∀ i, Test ρ (fun x => F x i) A) :
    Test ρ (fun x => ∀ i, F x i) (Fintype.card ι*(A+1)+1) := by
  have h := Runs.prod (A := A) (ρ := ρ) univ
    (fun x i => if F x i then 1 else 0) (fun i _ => hF i)
  rw [card_univ] at h
  refine h.congr fun x => ?_
  by_cases hx : ∀ i, F x i
  · simp [hx]
  · rw [ite_eq_right hx]
    obtain ⟨i,hi⟩ := not_forall.mp hx
    exact prod_eq_zero (mem_univ i) (by simp [hi])

theorem all_fin {n : ℕ} (F : X → Fin n → Prop) (hF : ∀ i, Test ρ (fun x => F x i) A) :
    Test ρ (fun x => ∀ i, F x i) (n*(A+1)+1) := by
  simpa only [Fintype.card_fin] using all F hF

end Test

end GraphClustering.NetFit
end
