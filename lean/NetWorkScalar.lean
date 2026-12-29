module

public import NetEval

/-! The real-operation model for the candidate lists. A scalar instruction
reads an input or a literal, performs arithmetic, or takes a square root.
A conditional charges a comparison and a branch, including both scalar
subexpressions in the budget. Safety includes every division and square root. -/

@[expose] public section
noncomputable section
open Finset Filter Real GraphClustering.Degree GraphClustering.NetEval
open scoped Topology Classical
namespace GraphClustering.CandidateNet.Work

variable {α β X : Type*} {ρ : X → α → ℝ} {D : X → Prop}
variable {f g : X → ℝ} {P Q : X → Prop} {a b : ℕ}


def charge : Expr α → ℕ
  | .var _ | .zero | .one => 1
  | .add u v | .sub u v | .mul u v | .div u v => charge u + charge v + 1
  | .sqrt u => charge u + 1
  | .branch x y u v => charge x + charge y + charge u + charge v + 2

theorem charge_le (t : Expr α) : charge t ≤ 2 * t.ops := by
  induction t <;> simp only [charge,Expr.ops] <;> omega

def Scalar (ρ : X → α → ℝ) (D : X → Prop) (f : X → ℝ) (a : ℕ) : Prop :=
  ∃ t : Expr α, t.ops ≤ a ∧ ∀ x, D x → t.safe (ρ x) ∧ t.eval (ρ x) = f x

def Tests (ρ : X → α → ℝ) (D : X → Prop) (P : X → Prop) (a : ℕ) : Prop :=
  Scalar ρ D (fun x => if P x then 1 else 0) a

theorem Scalar.read (ρ : X → α → ℝ) (i : α) : Scalar ρ D (fun x => ρ x i) 1 :=
  ⟨.var i,le_rfl,fun _ _ => ⟨trivial,rfl⟩⟩

theorem Scalar.one (ρ : X → α → ℝ) : Scalar ρ D (fun _ => 1) 1 :=
  ⟨.one,le_rfl,fun _ _ => ⟨trivial,rfl⟩⟩

theorem Scalar.zero (ρ : X → α → ℝ) : Scalar ρ D (fun _ => 0) 1 :=
  ⟨.zero,le_rfl,fun _ _ => ⟨trivial,rfl⟩⟩

theorem Scalar.mono (hf : Scalar ρ D f a) (h : a ≤ b) : Scalar ρ D f b := by
  obtain ⟨t,ht,he⟩ := hf
  exact ⟨t,ht.trans h,he⟩

theorem Scalar.congr (hf : Scalar ρ D f a) (he : ∀ x, D x → f x = g x) : Scalar ρ D g a := by
  obtain ⟨t,ht,hh⟩ := hf
  exact ⟨t,ht,fun x h => ⟨(hh x h).1,(hh x h).2.trans (he x h)⟩⟩

theorem Scalar.restrict (hf : Scalar ρ D f a) (h : ∀ x, P x → D x) : Scalar ρ P f a := by
  obtain ⟨t,ht,hh⟩ := hf
  exact ⟨t,ht,fun x hx => hh x (h x hx)⟩

theorem Scalar.add (hf : Scalar ρ D f a) (hg : Scalar ρ D g b) :
    Scalar ρ D (fun x => f x + g x) (a+b+1) := by
  obtain ⟨t,ht,he⟩ := hf
  obtain ⟨s,hs,he'⟩ := hg
  refine ⟨.add t s,by simp only [Expr.ops]; omega,fun x hx => ?_⟩
  exact ⟨⟨(he x hx).1,(he' x hx).1⟩,by rw [Expr.eval,(he x hx).2,(he' x hx).2]⟩

theorem Scalar.sub (hf : Scalar ρ D f a) (hg : Scalar ρ D g b) :
    Scalar ρ D (fun x => f x - g x) (a+b+1) := by
  obtain ⟨t,ht,he⟩ := hf
  obtain ⟨s,hs,he'⟩ := hg
  refine ⟨.sub t s,by simp only [Expr.ops]; omega,fun x hx => ?_⟩
  exact ⟨⟨(he x hx).1,(he' x hx).1⟩,by rw [Expr.eval,(he x hx).2,(he' x hx).2]⟩

theorem Scalar.mul (hf : Scalar ρ D f a) (hg : Scalar ρ D g b) :
    Scalar ρ D (fun x => f x * g x) (a+b+1) := by
  obtain ⟨t,ht,he⟩ := hf
  obtain ⟨s,hs,he'⟩ := hg
  refine ⟨.mul t s,by simp only [Expr.ops]; omega,fun x hx => ?_⟩
  exact ⟨⟨(he x hx).1,(he' x hx).1⟩,by rw [Expr.eval,(he x hx).2,(he' x hx).2]⟩

theorem Scalar.div (hf : Scalar ρ D f a) (hg : Scalar ρ D g b)
    (hp : ∀ x, D x → 0 < g x) :
    Scalar ρ D (fun x => f x / g x) (a+b+1) := by
  obtain ⟨t,ht,he⟩ := hf
  obtain ⟨s,hs,he'⟩ := hg
  refine ⟨.div t s,by simp only [Expr.ops]; omega,fun x hx => ?_⟩
  exact ⟨⟨(he x hx).1,(he' x hx).1,(hp x hx).trans_eq (he' x hx).2.symm⟩,by rw [Expr.eval,(he x hx).2,(he' x hx).2]⟩

theorem Scalar.sq (hf : Scalar ρ D f a) : Scalar ρ D (fun x => f x ^ 2) (a+a+1) :=
  (hf.mul hf).congr fun _ _ => (_root_.sq _).symm

theorem Scalar.sqrt (hf : Scalar ρ D f a) (hp : ∀ x, D x → 0 ≤ f x) :
    Scalar ρ D (fun x => √(f x)) (a+1) := by
  obtain ⟨t,ht,he⟩ := hf
  refine ⟨.sqrt t,Nat.add_le_add_right ht _,fun x hx => ?_⟩
  exact ⟨⟨(he x hx).1,(hp x hx).trans_eq (he x hx).2.symm⟩,by rw [Expr.eval,(he x hx).2]⟩

theorem Scalar.abs (hf : Scalar ρ D f a) :
    Scalar ρ D (fun x => |f x|) (1+a+a+(1+a+1)+1) := by
  obtain ⟨t,ht,he⟩ := hf
  refine ⟨.branch .zero t t (.sub .zero t),by simp only [Expr.ops]; omega,fun x hx => ?_⟩
  have hm := he x hx
  refine ⟨⟨trivial,hm.1,hm.1,trivial,hm.1⟩,?_⟩
  simp only [Expr.eval,hm.2,zero_sub]
  split
  · exact (abs_of_nonneg ‹_›).symm
  · exact (abs_of_neg (lt_of_not_ge ‹_›)).symm

theorem Scalar.sum {ι : Type*} (s : Finset ι) (f : X → ι → ℝ)
    (hf : ∀ i ∈ s, Scalar ρ D (fun x => f x i) a) :
    Scalar ρ D (fun x => ∑ i ∈ s, f x i) (s.card * (a+1) + 1) := by
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty,card_empty,zero_mul,zero_add] using Scalar.zero (D := D) ρ
  | @insert i s hi ih =>
    have h := (hf i (mem_insert_self ..)).add (ih fun j hj => hf j (mem_insert_of_mem hj))
    refine (h.mono ?_).congr (fun _ _ => ?_)
    · rw [card_insert_of_notMem hi, Nat.add_mul, Nat.one_mul]
      omega
    · rw [sum_insert hi]

theorem Scalar.sum_fin {k : ℕ} (f : X → Fin k → ℝ)
    (hf : ∀ i, Scalar ρ D (fun x => f x i) a) :
    Scalar ρ D (fun x => ∑ i, f x i) (k * (a+1) + 1) := by
  simpa only [card_univ,Fintype.card_fin] using Scalar.sum univ f (fun i _ => hf i)

theorem Scalar.substitute (t : Expr β) (ht : t.ops ≤ a) {σ : X → β → ℝ}
    (hu : ∀ x, D x → t.safe (σ x) ∧ t.eval (σ x) = f x)
    (hs : ∀ i, Scalar ρ D (fun x => σ x i) b) :
    Scalar ρ D f (a*(b+1)) := by
  choose w hw using hs
  refine ⟨t.bind w,(Expr.ops_bind (fun i => (hw i).1) t).trans (Nat.mul_le_mul_right _ ht),?_⟩
  intro x hx
  have hσ : (fun i => (w i).eval (ρ x)) = σ x := funext fun i => ((hw i).2 x hx).2
  refine ⟨t.safe_bind (fun i => ((hw i).2 x hx).1) ?_,?_⟩
  · rw [hσ]
    exact (hu x hx).1
  · rw [Expr.eval_bind,hσ]
    exact (hu x hx).2

theorem Scalar.le (hf : Scalar ρ D f a) (hg : Scalar ρ D g b) :
    Tests ρ D (fun x => f x ≤ g x) (a+b+3) := by
  obtain ⟨t,ht,he⟩ := hf
  obtain ⟨s,hs,he'⟩ := hg
  refine ⟨.branch t s .one .zero,by simp only [Expr.ops]; omega,fun x hx => ?_⟩
  exact ⟨⟨(he x hx).1,(he' x hx).1,trivial,trivial⟩,
    by simp only [Expr.eval,(he x hx).2,(he' x hx).2]⟩

theorem Tests.mono (h : Tests ρ D P a) (h' : a ≤ b) : Tests ρ D P b := Scalar.mono h h'

theorem Tests.congr (h : Tests ρ D P a) (he : ∀ x, D x → (P x ↔ Q x)) :
    Tests ρ D Q a := Scalar.congr h fun x hx => by simp only [he x hx]

theorem Tests.always (ρ : X → α → ℝ) : Tests ρ D (fun _ => True) 1 := by
  simpa [Tests] using Scalar.one (D := D) ρ

theorem Tests.and (h : Tests ρ D P a) (h' : Tests ρ D Q b) :
    Tests ρ D (fun x => P x ∧ Q x) (a+b+1) := by
  refine Scalar.congr (Scalar.mul h h') ?_
  intro x _
  by_cases hp : P x <;> simp [hp]

theorem Tests.not (h : Tests ρ D P a) : Tests ρ D (fun x => ¬P x) (1+a+1) := by
  refine Scalar.congr ((Scalar.one ρ).sub h) ?_
  intro x _
  by_cases hp : P x <;> simp [hp]

theorem Tests.conditional (h : Tests ρ D P a) (ha : 1 ≤ a) (c : Bool) :
    Tests ρ D (fun x => c = true → P x) a := by
  cases c
  · exact ((Tests.always ρ).mono ha).congr (fun _ _ => by simp)
  · exact h.congr (fun _ _ => by simp)

theorem Scalar.lt (hf : Scalar ρ D f a) (hg : Scalar ρ D g b) :
    Tests ρ D (fun x => f x < g x) (1+(b+a+3)+1) :=
  (hg.le hf).not.congr fun _ _ => not_le

theorem Scalar.eq (hf : Scalar ρ D f a) (hg : Scalar ρ D g b) :
    Tests ρ D (fun x => f x = g x) ((a+b+3)+(b+a+3)+1) :=
  ((hf.le hg).and (hg.le hf)).congr fun _ _ => le_antisymm_iff.symm

theorem Tests.all {ι : Type*} (s : Finset ι) (P : X → ι → Prop)
    (h : ∀ i ∈ s, Tests ρ D (fun x => P x i) a) :
    Tests ρ D (fun x => ∀ i ∈ s, P x i) (s.card*(a+1)+1) := by
  induction s using Finset.induction_on with
  | empty => simpa using Tests.always (D := D) ρ
  | @insert i s hi ih =>
    have hu := (h i (mem_insert_self ..)).and (ih fun j hj => h j (mem_insert_of_mem hj))
    refine (hu.mono ?_).congr (fun _ _ => ?_)
    · rw [card_insert_of_notMem hi,Nat.add_mul,Nat.one_mul]
      omega
    · simp

theorem Tests.all_fin {k : ℕ} (P : X → Fin k → Prop)
    (h : ∀ i, Tests ρ D (fun x => P x i) a) :
    Tests ρ D (fun x => ∀ i, P x i) (k * (a+1) + 1) := by
  simpa only [card_univ,Fintype.card_fin,mem_univ,true_implies] using
    Tests.all univ P (fun i _ => h i)

theorem Tests.unpack (h : Tests ρ D P a) :
    ∃ t : Expr α, t.ops ≤ a ∧ ∀ x, D x → t.safe (ρ x) ∧ (1 ≤ t.eval (ρ x) ↔ P x) := by
  obtain ⟨t,ht,he⟩ := h
  refine ⟨t,ht,fun x hx => ⟨(he x hx).1,?_⟩⟩
  rw [(he x hx).2]
  by_cases hp : P x <;> simp [hp]

end GraphClustering.CandidateNet.Work
end
