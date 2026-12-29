module

public import CycleDiagComponentsBase
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Find

/-! Appendix P. Alternating components of a factor matching and a
partial noise matching. The first return to a previously visited factor
either closes a loop or exposes the second unpaired end of a path. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
namespace GraphClustering.Cycle.Diag

open Finset
open scoped Classical
universe u
variable {α : Type u} {m f : α → α}

private structure Block (m f : α → α) where
  len : ℕ
  loop : Bool
  slots : (Fin (len + 1) × Bool) ↪ α
  mate : ∀ i, m (slots (i,false)) = slots (i,true)
  step : ∀ i : Fin len, f (slots (i.castSucc,true)) = slots (i.succ,false)
  wrap : loop = true → f (slots (Fin.last len,true)) = slots (0,false)
  first : loop = false → f (slots (0,false)) = slots (0,false)
  last : loop = false → f (slots (Fin.last len,true)) = slots (Fin.last len,true)

private def trail (m f : α → α) (a : α) : ℕ → α
  | 0 => a
  | j+1 => f (m (trail m f a j))

private def collision (p : ℕ → α) (m : α → α) (n : ℕ) : Prop :=
  ∃ i < n, p n = p i ∨ p n = m (p i)

private theorem collision_exists [Fintype α] (p : ℕ → α) (m : α → α) :
    ∃ n, collision p m n := by
  by_contra hs
  have hinj : Function.Injective (fun i : Fin (Fintype.card α + 1) => p i) := by
    intro i j h
    rcases lt_trichotomy i.val j.val with h' | h' | h'
    · exact False.elim (hs ⟨j, i, h', .inl h.symm⟩)
    · exact Fin.ext h'
    · exact False.elim (hs ⟨i, j, h', .inl h⟩)
  have h := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_fin] at h
  omega

private theorem no_collision {p : ℕ → α} {d : ℕ}
    (hm : Function.Involutive m) (hfix : ∀ x, m x ≠ x)
    (hn : ∀ i < d+1, ¬collision p m i) {i j : ℕ} (hi : i ≤ d) (hj : j ≤ d) :
    (p i = p j → i = j) ∧ p i ≠ m (p j) := by
  rcases lt_trichotomy i j with h | h | h
  · exact ⟨fun e => False.elim (hn j (by omega) ⟨i,h,.inl e.symm⟩),
      fun e => hn j (by omega) ⟨i,h,.inr (hm.eq_iff.mp e.symm)⟩⟩
  · subst j
    exact ⟨fun _ => rfl, Ne.symm (hfix _)⟩
  · exact ⟨fun e => False.elim (hn i (by omega) ⟨j,h,.inl e⟩),
      fun e => hn i (by omega) ⟨j,h,.inr e⟩⟩

private theorem trail_closes {p : ℕ → α} {d : ℕ}
    (hm : Function.Involutive m) (hfix : ∀ x, m x ≠ x) (hf : Function.Involutive f)
    (hp : ∀ j, p (j+1) = f (m (p j)))
    (hn : ∀ i < d+1, ¬collision p m i) (hc : collision p m (d+1)) :
    f (m (p d)) = p 0 ∨ f (m (p d)) = m (p d) := by
  obtain ⟨i,hi,h|h⟩ := hc
  · cases i with
    | zero => exact .inl ((hp d).symm.trans h)
    | succ i =>
      rw [hp d, hp i] at h
      have := (no_collision hm hfix hn (le_refl d) (show i ≤ d by omega)).1
        (hm.injective (hf.injective h))
      omega
  · rw [hp d] at h
    by_cases he : i = d
    · exact .inr (he ▸ h)
    have he' := (hp i).trans (hf.eq_iff.mp h).symm
    exact False.elim ((no_collision hm hfix hn (by omega : i+1 ≤ d) (le_refl d)).2 he')

private def trailSlots (p : ℕ → α) (m : α → α) (d : ℕ) :
    Fin (d+1) × Bool → α := fun i => if i.2 then m (p i.1) else p i.1

private theorem trailSlots_inj {p : ℕ → α} {d : ℕ}
    (hm : Function.Involutive m) (hfix : ∀ x, m x ≠ x)
    (hn : ∀ i < d+1, ¬collision p m i) :
    Function.Injective (trailSlots p m d) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ h
  have h₁ := no_collision hm hfix hn (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt)
  have h₂ := no_collision hm hfix hn (Nat.le_of_lt_succ j.isLt) (Nat.le_of_lt_succ i.isLt)
  cases b <;> cases c
  · exact Prod.ext (Fin.ext (h₁.1 h)) rfl
  · exact False.elim (h₁.2 h)
  · exact False.elim (h₂.2 h.symm)
  · exact Prod.ext (Fin.ext (h₁.1 (hm.injective h))) rfl

private theorem find_block [Fintype α]
    (hm : Function.Involutive m) (hfix : ∀ x, m x ≠ x) (hf : Function.Involutive f)
    (S : Finset α) (hs : S.Nonempty)
    (hM : ∀ a ∈ S, m a ∈ S) (hF : ∀ a ∈ S, f a ∈ S) :
    ∃ B : Block m f, ∀ j, B.slots j ∈ S := by
  have hstart : ∃ a ∈ S, ∀ x ∈ S, f x = x → f a = a := by
    by_cases h : ∃ a ∈ S, f a = a
    · obtain ⟨a,ha,h⟩ := h
      exact ⟨a,ha,fun _ _ _ => h⟩
    · obtain ⟨a,ha⟩ := hs
      exact ⟨a,ha,fun x hx e => False.elim (h ⟨x,hx,e⟩)⟩
  obtain ⟨a,ha,ha'⟩ := hstart
  let p := trail m f a
  have hp : ∀ i, p (i+1) = f (m (p i)) := fun _ => rfl
  have hs' : ∀ i, p i ∈ S := by
    intro i
    induction i with
    | zero => exact ha
    | succ i ih => exact hF _ (hM _ ih)
  have h := collision_exists p m
  have hc := Nat.find_spec h
  have hn : ∀ i < Nat.find h, ¬collision p m i := fun _ => Nat.find_min h
  cases he : Nat.find h with
  | zero =>
    rw [he] at hc
    obtain ⟨i,hi,_⟩ := hc
    omega
  | succ d =>
    rw [he] at hc hn
    let w : Fin (d+1) × Bool ↪ α := ⟨trailSlots p m d, trailSlots_inj hm hfix hn⟩
    have hw : ∀ j, w j ∈ S := by
      rintro ⟨i,_|_⟩
      · exact hs' _
      · exact hM _ (hs' _)
    rcases trail_closes hm hfix hf hp hn hc with hloop | hpath
    · exact ⟨⟨d,true,w,fun _ => rfl,fun _ => rfl,fun _ => hloop,
        fun h => by contradiction,fun h => by contradiction⟩,hw⟩
    · exact ⟨⟨d,false,w,fun _ => rfl,fun _ => rfl,fun h => by contradiction,
        fun _ => ha' _ (hM _ (hs' d)) hpath,fun _ => hpath⟩,hw⟩

private theorem Block.stable (B : Block m f)
    (hm : Function.Involutive m) (hf : Function.Involutive f) {a : α}
    (ha : a ∈ Set.range B.slots) :
    m a ∈ Set.range B.slots ∧ f a ∈ Set.range B.slots := by
  obtain ⟨⟨i,b⟩,rfl⟩ := ha
  cases b
  · refine ⟨⟨(i,true),(B.mate i).symm⟩,?_⟩
    induction i using Fin.cases with
    | zero =>
      cases h : B.loop with
      | true => exact ⟨(Fin.last B.len,true), hf.eq_iff.mp (B.wrap h)⟩
      | false => exact ⟨(0,false),(B.first h).symm⟩
    | succ j => exact ⟨(j.castSucc,true),hf.eq_iff.mp (B.step j)⟩
  · refine ⟨⟨(i,false),hm.eq_iff.mp (B.mate i)⟩,?_⟩
    induction i using Fin.lastCases with
    | last =>
      cases h : B.loop with
      | true => exact ⟨(0,false),(B.wrap h).symm⟩
      | false => exact ⟨(Fin.last B.len,true),(B.last h).symm⟩
    | cast j => exact ⟨(j.succ,false),(B.step j).symm⟩

private theorem partition [Fintype α]
    (hm : Function.Involutive m) (hfix : ∀ x, m x ≠ x) (hf : Function.Involutive f)
    (S : Finset α) (hM : ∀ a ∈ S, m a ∈ S) (hF : ∀ a ∈ S, f a ∈ S) :
    ∃ P : Finset (Block m f),
      (∀ B ∈ P, ∀ j, B.slots j ∈ S) ∧
      ∀ x ∈ S, ∃! B, B ∈ P ∧ x ∈ Set.range B.slots := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hs : S.Nonempty
    · obtain ⟨B,hB⟩ := find_block hm hfix hf S hs hM hF
      let T := S.filter fun x => x ∉ Set.range B.slots
      have ht : T ⊂ S :=
        (ssubset_iff_of_subset (filter_subset _ _)).mpr
          ⟨B.slots (0,false),hB _,fun h => (mem_filter.mp h).2 ⟨_,rfl⟩⟩
      have htM : ∀ a ∈ T, m a ∈ T := by
        intro a ha
        obtain ⟨h,hn⟩ := mem_filter.mp ha
        refine mem_filter.mpr ⟨hM a h,fun hm' => hn ?_⟩
        simpa only [hm a] using (B.stable hm hf hm').1
      have htF : ∀ a ∈ T, f a ∈ T := by
        intro a ha
        obtain ⟨h,hn⟩ := mem_filter.mp ha
        refine mem_filter.mpr ⟨hF a h,fun hf' => hn ?_⟩
        simpa only [hf a] using (B.stable hm hf hf').2
      obtain ⟨P,hP,hU⟩ := ih T ht htM htF
      refine ⟨insert B P, ?_, ?_⟩
      · intro D hD j
        rcases mem_insert.mp hD with rfl|hD
        · exact hB _
        · exact (mem_filter.mp (hP D hD j)).1
      · intro x hx
        by_cases hb : x ∈ Set.range B.slots
        · refine ⟨B,⟨mem_insert_self _ _,hb⟩,?_⟩
          rintro D ⟨hD,j,rfl⟩
          exact (mem_insert.mp hD).resolve_right fun h =>
            (mem_filter.mp (hP D h j)).2 hb
        · obtain ⟨D,⟨hD,hxD⟩,hu⟩ := hU x (mem_filter.mpr ⟨hx,hb⟩)
          refine ⟨D,⟨mem_insert_of_mem hD,hxD⟩,?_⟩
          rintro E ⟨hE,hxE⟩
          apply hu
          exact ⟨(mem_insert.mp hE).resolve_left fun e => hb (e ▸ hxE),hxE⟩
    · exact ⟨∅, by simp, fun x hx => False.elim (hs ⟨x,hx⟩)⟩

/-- Both involutions preserve each component, and every slot occurs
once in the resulting family. No assumption on its trace is required. -/
theorem pieces_exist [Fintype α]
    (hm : Function.Involutive m) (hfix : ∀ x, m x ≠ x) (hf : Function.Involutive f) :
    Nonempty (Pieces m f) := by
  obtain ⟨P,_,hU⟩ := partition hm hfix hf univ (fun _ _ => mem_univ _) (fun _ _ => mem_univ _)
  let slots : (Σ c : ↥P, Fin (c.val.len+1) × Bool) → α := fun s => s.1.val.slots s.2
  have hi : Function.Injective slots := by
    rintro ⟨B,i⟩ ⟨D,j⟩ h
    change B.val.slots i = D.val.slots j at h
    have he : B = D := Subtype.ext <| (hU _ (mem_univ (B.val.slots i))).unique
      ⟨B.property, i,rfl⟩ ⟨D.property,j,h.symm⟩
    subst D
    rw [B.val.slots.injective h]
  have hs : Function.Surjective slots := by
    intro x
    obtain ⟨B,⟨hB,j,hj⟩,_⟩ := hU x (mem_univ x)
    exact ⟨⟨⟨B,hB⟩,j⟩,hj⟩
  exact ⟨{ C := ↥P
           len := fun c => c.val.len
           loop := fun c => c.val.loop
           slots := Equiv.ofBijective slots ⟨hi,hs⟩
           mate := fun c => c.val.mate
           step := fun c => c.val.step
           wrap := fun c => c.val.wrap
           first := fun c => c.val.first
           last := fun c => c.val.last }⟩

end GraphClustering.Cycle.Diag
end
