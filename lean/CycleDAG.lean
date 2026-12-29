module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Straight-line evaluation on a domain X of admissible inputs.
A register contains one function of the input. A gate may refer to
any earlier register. The two costs count binary field operations
and square roots separately. Inputs and fixed real literals are free.
The divisor and radicand requirements hold on the whole domain. -/

@[expose] public section
noncomputable section
namespace GraphClustering.Cycle.Compute
open Finset

variable {X : Type*}

/-- One gate, with the same operands for every input. -/
inductive Gate (S : Set (X → ℝ)) : ℕ → ℕ → (X → ℝ) → Prop
  | add {f g} : f ∈ S → g ∈ S → Gate S 1 0 (fun x => f x + g x)
  | sub {f g} : f ∈ S → g ∈ S → Gate S 1 0 (fun x => f x - g x)
  | mul {f g} : f ∈ S → g ∈ S → Gate S 1 0 (fun x => f x * g x)
  | div {f g} : f ∈ S → g ∈ S → (∀ x, g x ≠ 0) → Gate S 1 0 (fun x => f x / g x)
  | sqrt {f} : f ∈ S → (∀ x, 0 ≤ f x) → Gate S 0 1 (fun x => Real.sqrt (f x))

/-- Straight-line program with at most b field gates and r square
roots, leaving the functions in T available for later computations. -/
inductive Run (S : Set (X → ℝ)) : ℕ → ℕ → Set (X → ℝ) → Prop
  | nil : Run S 0 0 (S ∪ Set.range (fun c : ℝ => fun _ : X => c))
  | step {a r T b s f} : Run S a r T → Gate T b s f → Run S (a+b) (r+s) (insert f T)
  | pad {a r T b s} : Run S a r T → a ≤ b → r ≤ s → Run S b s T

def Fits (S : Set (X → ℝ)) (b : ℕ) (f : X → ℝ) : Prop :=
  ∃ T, Run S b 0 T ∧ f ∈ T

def FitsAll {ι : Type*} (S : Set (X → ℝ)) (b r : ℕ) (F : ι → X → ℝ) : Prop :=
  ∃ T, Run S b r T ∧ ∀ i, F i ∈ T

variable {S T U V : Set (X → ℝ)} {a b p q r s : ℕ} {f g : X → ℝ}

theorem Gate.weaken (hf : Gate S a r f) (h : S ⊆ T) : Gate T a r f := by
  cases hf with
  | add h₁ h₂ => exact .add (h h₁) (h h₂)
  | sub h₁ h₂ => exact .sub (h h₁) (h h₂)
  | mul h₁ h₂ => exact .mul (h h₁) (h h₂)
  | div h₁ h₂ hn => exact .div (h h₁) (h h₂) hn
  | sqrt h₁ hn => exact .sqrt (h h₁) hn

namespace Run

theorem contains (h : Run S a r T) :
    S ∪ Set.range (fun c : ℝ => fun _ : X => c) ⊆ T := by
  induction h with
  | nil => exact Set.Subset.rfl
  | step _ _ ih => exact ih.trans (Set.subset_insert _ _)
  | pad _ _ _ ih => exact ih

theorem inputs (h : Run S a r T) : S ⊆ T := Set.subset_union_left.trans h.contains

theorem const (h : Run S a r T) (c : ℝ) : (fun _ : X => c) ∈ T :=
  h.contains (Or.inr ⟨c,rfl⟩)

/-- Append another program using any of the existing registers as
inputs, preserving all previously computed values. -/
theorem append (h : Run S a r T) (h' : Run U b s V) (hu : U ⊆ T) :
    ∃ W, Run S (a+b) (r+s) W ∧ T ⊆ W ∧ V ⊆ W := by
  induction h' with
  | nil =>
    refine ⟨T,h,Set.Subset.rfl,?_⟩
    rintro f (hf | ⟨c,rfl⟩)
    · exact hu hf
    · exact h.const c
  | @step a' r' V b' s' f hV hgate ih =>
    obtain ⟨W,hW,ht,hw⟩ := ih
    refine ⟨insert f W, ?_, ht.trans (Set.subset_insert _ _), Set.insert_subset_insert hw⟩
    rw [← Nat.add_assoc, ← Nat.add_assoc]
    exact hW.step (hgate.weaken hw)
  | pad _ hab hrs ih =>
    obtain ⟨W,hW,ht,hw⟩ := ih
    exact ⟨W,hW.pad (Nat.add_le_add_left hab _) (Nat.add_le_add_left hrs _),ht,hw⟩

theorem extend (h : Run S a r T) (hf : Fits U b f) (hu : U ⊆ T) :
    ∃ W, Run S (a+b) r W ∧ T ⊆ W ∧ f ∈ W := by
  obtain ⟨_,hV,hf⟩ := hf
  obtain ⟨W,hW,ht,hw⟩ := h.append hV hu
  exact ⟨W,hW,ht,hw hf⟩

end Run

namespace Fits

theorem input (hf : f ∈ S) : Fits S 0 f := ⟨_,.nil,Or.inl hf⟩

theorem const (S : Set (X → ℝ)) (c : ℝ) : Fits S 0 (fun _ => c) :=
  ⟨_,.nil,Or.inr ⟨c,rfl⟩⟩

theorem mono (hf : Fits S a f) (hab : a ≤ b) : Fits S b f := by
  obtain ⟨T,hT,ht⟩ := hf
  exact ⟨T,hT.pad hab le_rfl,ht⟩

theorem congr (hf : Fits S a f) (he : ∀ x, f x = g x) : Fits S a g :=
  (funext he : f = g) ▸ hf

theorem weaken (hf : Fits S a f) (h : S ⊆ T) : Fits T a f := by
  obtain ⟨W,hW,_,hw⟩ := (Run.nil (S := T)).extend hf (h.trans Set.subset_union_left)
  exact ⟨W,by simpa using hW,hw⟩

theorem pair {u : X → ℝ} (hf : Fits S a f) (hg : Fits S b g)
    (h : ∀ T : Set (X → ℝ), f ∈ T → g ∈ T → Gate T 1 0 u) :
    Fits S (a+b+1) u := by
  obtain ⟨T,hT,ht⟩ := hf
  obtain ⟨W,hW,hw,hg⟩ := hT.extend hg hT.inputs
  exact ⟨insert u W,hW.step (h W (hw ht) hg),Set.mem_insert _ _⟩

theorem add (hf : Fits S a f) (hg : Fits S b g) :
    Fits S (a+b+1) (fun x => f x + g x) := hf.pair hg fun _ => Gate.add

theorem sub (hf : Fits S a f) (hg : Fits S b g) :
    Fits S (a+b+1) (fun x => f x - g x) := hf.pair hg fun _ => Gate.sub

theorem mul (hf : Fits S a f) (hg : Fits S b g) :
    Fits S (a+b+1) (fun x => f x * g x) := hf.pair hg fun _ => Gate.mul

theorem div (hf : Fits S a f) (hg : Fits S b g) (hn : ∀ x, g x ≠ 0) :
    Fits S (a+b+1) (fun x => f x / g x) := hf.pair hg fun _ hf hg => .div hf hg hn

theorem pow (hf : Fits S a f) (k : ℕ) :
    Fits S (k*(a+1)) (fun x => (f x)^k) := by
  induction k with
  | zero => simpa using const S 1
  | succ k ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc]
    exact (ih.mul hf).congr (fun _ => (pow_succ _ _).symm)

variable {ι : Type*}

theorem sum (s : Finset ι) (F : ι → X → ℝ) (h : ∀ i ∈ s, Fits S b (F i)) :
    Fits S (s.card*(b+1)) (fun x => ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const S 0
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi, Nat.succ_mul, ← Nat.add_assoc]
    refine ((ih fun j hj => h j (mem_insert_of_mem hj)).add (h i (mem_insert_self _ _))).congr ?_
    intro x
    rw [sum_insert hi, add_comm]

theorem sum_univ [Fintype ι] (F : ι → X → ℝ) (h : ∀ i, Fits S b (F i)) :
    Fits S (Fintype.card ι*(b+1)) (fun x => ∑ i, F i x) :=
  sum univ F fun i _ => h i

theorem prod (s : Finset ι) (F : ι → X → ℝ) (h : ∀ i ∈ s, Fits S b (F i)) :
    Fits S (s.card*(b+1)) (fun x => ∏ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const S 1
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi, Nat.succ_mul, ← Nat.add_assoc]
    refine ((ih fun j hj => h j (mem_insert_of_mem hj)).mul (h i (mem_insert_self _ _))).congr ?_
    intro x
    rw [prod_insert hi, mul_comm]

end Fits

variable {ι : Type*} {F G : ι → X → ℝ}

namespace FitsAll

theorem mono (h : FitsAll S a r F) (hab : a ≤ b) : FitsAll S b r F := by
  obtain ⟨T,hT,ht⟩ := h
  exact ⟨T,hT.pad hab le_rfl,ht⟩

theorem congr (h : FitsAll S a r F) (he : ∀ i x, F i x = G i x) : FitsAll S a r G :=
  (funext (fun i => funext (he i)) : F = G) ▸ h

theorem get (h : FitsAll S a 0 F) (i : ι) : Fits S a (F i) := by
  obtain ⟨T,hT,ht⟩ := h
  exact ⟨T,hT,ht i⟩

theorem collect (s : Finset ι) (F : ι → X → ℝ) (h : ∀ i ∈ s, Fits S b (F i)) :
    ∃ T, Run S (s.card*b) 0 T ∧ ∀ i ∈ s, F i ∈ T := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨_, by rw [card_empty, Nat.zero_mul]; exact .nil, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨T,hT,ht⟩ := ih fun j hj => h j (mem_insert_of_mem hj)
    obtain ⟨W,hW,hw,hiw⟩ := hT.extend (h i (mem_insert_self _ _)) hT.inputs
    rw [card_insert_of_notMem hi, Nat.succ_mul]
    refine ⟨W,hW,?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · exact hiw
    · exact hw (ht j hj)

theorem of_fits [Fintype ι] (F : ι → X → ℝ) (h : ∀ i, Fits S b (F i)) :
    FitsAll S (Fintype.card ι*b) 0 F := by
  obtain ⟨T,hT,ht⟩ := collect univ F fun i _ => h i
  exact ⟨T,hT,fun i => ht i (mem_univ i)⟩

end FitsAll

theorem Run.extendAll (h : Run S a r T) (hf : FitsAll U b s F) (hu : U ⊆ T) :
    ∃ W, Run S (a+b) (r+s) W ∧ T ⊆ W ∧ ∀ i, F i ∈ W := by
  obtain ⟨_,hV,hf⟩ := hf
  obtain ⟨W,hW,ht,hw⟩ := h.append hV hu
  exact ⟨W,hW,ht,fun i => hw (hf i)⟩

/-- One square root is computed once before evaluating all outputs. -/
theorem fitsAll_sqrt [Fintype ι] {z : X → ℝ} (h : Fits S a z) (hz : ∀ x, 0 ≤ z x)
    (F : ι → X → ℝ)
    (hf : ∀ i, Fits (insert (fun x => Real.sqrt (z x)) S) b (F i)) :
    FitsAll S (a + Fintype.card ι*b) 1 F := by
  obtain ⟨T,hT,ht⟩ := h
  have hroot := hT.step (Gate.sqrt ht hz)
  obtain ⟨W,hW,_,hw⟩ := hroot.extendAll (FitsAll.of_fits F hf)
    (Set.insert_subset_insert hT.inputs)
  exact ⟨W,hW,hw⟩

end GraphClustering.Cycle.Compute
end
