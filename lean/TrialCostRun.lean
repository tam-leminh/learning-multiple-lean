module

public import GraphPacketCode

/-! Straight-line computations with guarded divisions and comparisons. Intermediate registers can be reused. -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace GraphClustering.TrialCost

variable {X : Type} {S T U V : Set (X → ℝ)} {a b c d : ℕ}
  {f g h i : X → ℝ}


inductive Instr
  | add | sub | mul | div | root | choose

def Instr.eval (a b c d : ℝ) : Instr → ℝ
  | .add => a + b
  | .sub => a - b
  | .mul => a * b
  | .div => if b = 0 then 0 else a / b
  | .root => if a < 0 then 0 else Real.sqrt a
  | .choose => if a ≤ b then c else d

theorem Instr.div_eq (x y z t : ℝ) : Instr.div.eval x y z t = x/y := by
  by_cases h : y = 0 <;> simp [Instr.eval,h]

theorem Instr.root_eq (x y z t : ℝ) : Instr.root.eval x y z t = Real.sqrt x := by
  change (if x < 0 then 0 else Real.sqrt x) = _
  split
  next h => exact (Real.sqrt_eq_zero_of_nonpos h.le).symm
  next => rfl

inductive Run (S : Set (X → ℝ)) : ℕ → Set (X → ℝ) → Prop
  | nil : Run S 0 (S ∪ Set.range (fun c : ℝ => fun _ : X => c))
  | step {a : ℕ} {T : Set (X → ℝ)} {f g h i : X → ℝ} : Run S a T → (op : Instr) → f ∈ T → g ∈ T → h ∈ T → i ∈ T →
      Run S (a+1) (insert (fun x => op.eval (f x) (g x) (h x) (i x)) T)
  | pad {a b : ℕ} {T : Set (X → ℝ)} : Run S a T → a ≤ b → Run S b T

def Can (S : Set (X → ℝ)) (a : ℕ) (f : X → ℝ) := ∃ T, Run S a T ∧ f ∈ T

namespace Run

theorem contains (h : Run S a T) :
    S ∪ Set.range (fun c : ℝ => fun _ : X => c) ⊆ T := by
  induction h with
  | nil => exact Set.Subset.rfl
  | step _ _ _ _ _ _ ih => exact ih.trans (Set.subset_insert _ _)
  | pad _ _ ih => exact ih

theorem inputs (h : Run S a T) : S ⊆ T := Set.subset_union_left.trans h.contains

theorem const (h : Run S a T) (c : ℝ) : (fun _ : X => c) ∈ T :=
  h.contains (Or.inr ⟨c,rfl⟩)

/-- Append another program using any of the existing registers as
inputs, preserving all previously computed values. -/
theorem append (h : Run S a T) (h' : Run U b V) (hu : U ⊆ T) :
    ∃ W, Run S (a+b) W ∧ T ⊆ W ∧ V ⊆ W := by
  induction h' with
  | nil =>
    refine ⟨T,h,Set.Subset.rfl,?_⟩
    rintro f (hf | ⟨c,rfl⟩)
    · exact hu hf
    · exact h.const c
  | step _ op hf hg hh hi ih =>
    obtain ⟨W,hW,ht,hw⟩ := ih
    rw [← Nat.add_assoc]
    exact ⟨_,hW.step op (hw hf) (hw hg) (hw hh) (hw hi),ht.trans (Set.subset_insert _ _),
      Set.insert_subset_insert hw⟩
  | pad _ hab ih =>
    obtain ⟨W,hW,ht,hw⟩ := ih
    exact ⟨W,hW.pad (Nat.add_le_add_left hab _),ht,hw⟩

theorem extend (h : Run S a T) (hf : Can U b f) (hu : U ⊆ T) :
    ∃ W, Run S (a+b) W ∧ T ⊆ W ∧ f ∈ W := by
  obtain ⟨_,hV,hf⟩ := hf
  obtain ⟨W,hW,ht,hw⟩ := h.append hV hu
  exact ⟨W,hW,ht,hw hf⟩

end Run

namespace Can

theorem input (hf : f ∈ S) : Can S 0 f := ⟨_,.nil,Or.inl hf⟩

theorem const (S : Set (X → ℝ)) (c : ℝ) : Can S 0 (fun _ => c) :=
  ⟨_,.nil,Or.inr ⟨c,rfl⟩⟩

theorem mono (hf : Can S a f) (hab : a ≤ b) : Can S b f := by
  obtain ⟨T,hT,ht⟩ := hf
  exact ⟨T,hT.pad hab,ht⟩

theorem congr (hf : Can S a f) (he : ∀ x, f x = g x) : Can S a g :=
  (funext he : f = g) ▸ hf

theorem weaken (hf : Can S a f) (h : S ⊆ T) : Can T a f := by
  obtain ⟨W,hW,_,hw⟩ := (Run.nil (S := T)).extend hf (h.trans Set.subset_union_left)
  exact ⟨W,by simpa using hW,hw⟩

end Can

namespace Can

theorem pair (hf : Can S a f) (hg : Can S b g) (op : Instr) :
    Can S (a+b+1) (fun x => op.eval (f x) (g x) 0 0) := by
  obtain ⟨T,hT,ht⟩ := hf
  obtain ⟨W,hW,hw,hg⟩ := hT.extend hg hT.inputs
  exact ⟨_,hW.step op (hw ht) hg (hW.const 0) (hW.const 0),Set.mem_insert _ _⟩

theorem add (hf : Can S a f) (hg : Can S b g) : Can S (a+b+1) (fun x => f x + g x) :=
  hf.pair hg .add

theorem sub (hf : Can S a f) (hg : Can S b g) : Can S (a+b+1) (fun x => f x - g x) :=
  hf.pair hg .sub

theorem mul (hf : Can S a f) (hg : Can S b g) : Can S (a+b+1) (fun x => f x * g x) :=
  hf.pair hg .mul

theorem div (hf : Can S a f) (hg : Can S b g) : Can S (a+b+1) (fun x => f x / g x) :=
  (hf.pair hg .div).congr (fun _ => Instr.div_eq _ _ _ _)

theorem root (hf : Can S a f) : Can S (a+1) (fun x => Real.sqrt (f x)) :=
  (hf.pair (const S 0) .root).congr (fun _ => Instr.root_eq _ _ _ _)

theorem inv (hf : Can S a f) : Can S (a+1) (fun x => (f x)⁻¹) := by
  simpa only [one_div,zero_add] using (const S 1).div hf

theorem branch (hf : Can S a f) (hg : Can S b g) (hh : Can S c h) (hi : Can S d i) :
    Can S (a+b+c+d+1) (fun x => if f x ≤ g x then h x else i x) := by
  obtain ⟨T,hT,ht⟩ := hf
  obtain ⟨U,hU,htu,hg⟩ := hT.extend hg hT.inputs
  obtain ⟨V,hV,huv,hh⟩ := hU.extend hh hU.inputs
  obtain ⟨W,hW,hvw,hi⟩ := hV.extend hi hV.inputs
  exact ⟨_,hW.step .choose (hvw (huv (htu ht))) (hvw (huv hg)) (hvw hh) hi,Set.mem_insert _ _⟩

variable {ι : Type}

theorem sum (s : Finset ι) (F : ι → X → ℝ) (h : ∀ i ∈ s, Can S b (F i)) :
    Can S (s.card*(b+1)) (fun x => ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const S 0
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi, Nat.succ_mul, ← Nat.add_assoc]
    refine ((ih fun j hj => h j (mem_insert_of_mem hj)).add (h i (mem_insert_self _ _))).congr ?_
    intro x
    rw [sum_insert hi, add_comm]

theorem sum_univ [Fintype ι] (F : ι → X → ℝ) (h : ∀ i, Can S b (F i)) :
    Can S (Fintype.card ι*(b+1)) (fun x => ∑ i, F i x) :=
  sum univ F fun i _ => h i

theorem collect (s : Finset ι) (F : ι → X → ℝ) (h : ∀ i ∈ s, Can S b (F i)) :
    ∃ T, Run S (s.card*b) T ∧ ∀ i ∈ s, F i ∈ T := by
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

theorem all [Fintype ι] (F : ι → X → ℝ) (hf : ∀ i, Can S b (F i)) :
    ∃ T, Run S (Fintype.card ι*b) T ∧ ∀ i, F i ∈ T := by
  obtain ⟨T,hT,ht⟩ := collect univ F (fun i _ => hf i)
  exact ⟨T,hT,fun i => ht i (mem_univ _)⟩

end Can

theorem ofRun (h : Cycle.Compute.Run S a b T) : Run S (a+b) T := by
  induction h with
  | nil => exact .nil
  | pad _ h₁ h₂ ih => exact ih.pad (Nat.add_le_add h₁ h₂)
  | step _ hg ih =>
    cases hg with
    | add h₁ h₂ =>
      rw [Nat.add_zero,Nat.add_right_comm]
      exact ih.step .add h₁ h₂ (ih.const 0) (ih.const 0)
    | sub h₁ h₂ =>
      rw [Nat.add_zero,Nat.add_right_comm]
      exact ih.step .sub h₁ h₂ (ih.const 0) (ih.const 0)
    | mul h₁ h₂ =>
      rw [Nat.add_zero,Nat.add_right_comm]
      exact ih.step .mul h₁ h₂ (ih.const 0) (ih.const 0)
    | div h₁ h₂ _ =>
      rw [Nat.add_zero,Nat.add_right_comm]
      simpa only [Instr.div_eq,Nat.add_zero] using ih.step .div h₁ h₂ (ih.const 0) (ih.const 0)
    | sqrt h₁ _ =>
      rw [Nat.add_zero,← Nat.add_assoc]
      simpa only [Instr.root_eq] using ih.step .root h₁ (ih.const 0) (ih.const 0) (ih.const 0)

theorem Can.ofFits (h : Cycle.Compute.Fits S a f) : Can S a f := by
  obtain ⟨T,ht,hf⟩ := h
  exact ⟨T,ofRun ht,hf⟩

theorem Can.sum_fin (n : ℕ) (F : Fin n → X → ℝ) (hf : ∀ i, Can S b (F i)) :
    Can S (n*(b+1)) (fun x => ∑ i, F i x) := by
  simpa only [Fintype.card_fin] using Can.sum_univ F hf

end GraphClustering.TrialCost
end
