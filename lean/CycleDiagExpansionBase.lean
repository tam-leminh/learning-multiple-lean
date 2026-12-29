module

public import CycleDiag

/-! Unfold all score choices as a trace order, a labelling of its slots
and the subset carrying noise. A valid matching determines these subsets
uniquely, including the nonempty and proper requirements of centering. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
namespace GraphClustering.Cycle.Diag.Expansion

open Finset
open scoped Classical

variable {M : ℕ} {τ σ β : Type*} {mix : Bool} {k : τ → Order M}

abbrev Tags (k : τ → Order M) (mix : Bool) := ∀ i, ↥(Multi.active (k i).val mix)

abbrev Choices (β : Type*) (k : τ → Order M) (mix : Bool) :=
  ∀ i, Multi.Choice β (k i).val mix

def splitOrder (β τ : Type*) (M : ℕ) (mix : Bool) :
    (τ → Multi.ScoreChoice β M mix) ≃ Σ k : τ → Order M, Choices β k mix where
  toFun u := ⟨fun i => (u i).1, fun i => (u i).2⟩
  invFun u := fun i => ⟨u.1 i, u.2 i⟩
  left_inv _ := rfl
  right_inv _ := rfl

def splitTags (β : Type*) (k : τ → Order M) (mix : Bool) :
    Choices β k mix ≃ (Pts k → β) × Tags k mix where
  toFun u := (fun a => (u a.1).1 a.2, fun i => (u i).2)
  invFun p := fun i => (fun x => p.1 ⟨i,x⟩, p.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

def marks (d : Tags k mix) [Fintype τ] : Finset (Pts k) :=
  univ.filter fun a => a.2 ∈ (d a.1).val

def agrees (d : Tags k mix) (f : Pts k → Pts k) : Prop :=
  ∀ a, f a ≠ a ↔ a.2 ∈ (d a.1).val

theorem agrees_unique {d e : Tags k mix} {f : Pts k → Pts k}
    (hd : agrees d f) (he : agrees e f) : d = e := by
  funext i
  apply Subtype.ext
  ext x
  exact (hd ⟨i,x⟩).symm.trans (he ⟨i,x⟩)

variable [DecidableEq τ]

theorem valid_agrees {f : Pts k → Pts k} (hf : Valid k mix f) :
    ∃ d : Tags k mix, agrees d f := by
  let S (i : τ) : Finset (Slot (k i).val) := univ.filter fun x => f ⟨i,x⟩ ≠ ⟨i,x⟩
  have hS (i : τ) : S i ∈ Multi.active (k i).val mix := by
    have hs : S i ∈ univ.powerset.erase ∅ := by
      refine mem_erase.mpr ⟨?_, mem_powerset.mpr (subset_univ _)⟩
      obtain ⟨x,hx⟩ := hf.noise i
      exact Nonempty.ne_empty ⟨x, mem_filter.mpr ⟨mem_univ _,hx⟩⟩
    unfold Multi.active
    split
    · refine mem_erase.mpr ⟨?_,hs⟩
      obtain ⟨x,hx⟩ := hf.mean ‹mix = true› i
      intro he
      exact (mem_filter.mp (show x ∈ S i from he.symm ▸ mem_univ x)).2 hx
    · exact hs
  refine ⟨fun i => ⟨S i, hS i⟩, ?_⟩
  intro a
  simp [S]

variable [Fintype τ] [DecidableEq σ] [DecidableEq β]

def entry (s : τ → σ) (w : Pts k → β) (a : Pts k) : σ × β :=
  (s a.1, w a)

/-- Degrees in each replicate and label are exactly the multiplicities of the
corresponding trace on the tagged positions. -/
theorem entry_count (s : τ → σ) (w : Pts k → β) (d : Tags k mix)
    (r : σ) (b : β) (i : τ) :
    ((marks d).filter fun a => a.1 = i ∧ entry s w a = (r,b)).card =
      Multi.byEntry s (fun j => Multi.degree (fun x => w ⟨j,x⟩) (d j).val) r b i := by
  unfold Multi.byEntry
  split
  next h =>
    symm
    unfold Multi.degree
    refine card_bij (fun x _ => (⟨i,x⟩ : Pts k)) ?_ ?_ ?_
    · intro x hx
      simp only [mem_filter] at hx
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hx.1⟩,rfl,Prod.ext h hx.2⟩
    · intro x _ y _ hxy
      simpa using hxy
    · rintro ⟨j,x⟩ hx
      obtain ⟨ha,rfl,hb⟩ := mem_filter.mp hx
      exact ⟨x, mem_filter.mpr ⟨(mem_filter.mp ha).2,congrArg Prod.snd hb⟩,rfl⟩
  next h =>
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro a ha
    obtain ⟨_,hi,hb⟩ := mem_filter.mp ha
    exact h ((congrArg s hi).symm.trans (congrArg Prod.fst hb))

omit [DecidableEq τ] [DecidableEq σ] [DecidableEq β] in
theorem match_iff (s : τ → σ) (w : Pts k → β) (d : Tags k mix) (f : Pts k → Pts k) :
    (Function.Involutive f ∧ (∀ a, f a ≠ a ↔ a ∈ marks d) ∧
      (∀ a ∈ marks d, (f a).1 ≠ a.1) ∧ ∀ a, entry s w (f a) = entry s w a) ↔
    Valid k mix f ∧ Shared s f ∧ (∀ a, w (f a) = w a) ∧ agrees d f := by
  simp only [marks, mem_filter, mem_univ, true_and, entry, Prod.mk.injEq]
  constructor
  · rintro ⟨hi,ha,hc,hw⟩
    refine ⟨⟨hi, fun a h => hc a ((ha a).mp h), ?_, ?_⟩,
      fun a => (hw a).1, fun a => (hw a).2, ha⟩
    · intro i
      obtain ⟨x,hx⟩ := Multi.active_nonempty (d i).property
      exact ⟨x, (ha ⟨i,x⟩).mpr hx⟩
    · rintro rfl i
      obtain ⟨x,hx⟩ := Multi.active_proper (d i).property
      exact ⟨x, not_ne_iff.mp (mt (ha ⟨i,x⟩).mp hx)⟩
  · rintro ⟨hf,hs,hw,ha⟩
    exact ⟨hf.inv, ha, fun a h => hf.cross a ((ha a).mpr h), fun a => ⟨hs a,hw a⟩⟩

end GraphClustering.Cycle.Diag.Expansion
end
