module

public import CycleMultiLabels

/-! Pair the active positions by an involution. Deleting the pair through
a fixed position is a bijection to matchings of the remaining set. -/

@[expose] public section
open Finset
open scoped Classical
namespace GraphClustering.Cycle.Diag
noncomputable section

variable {α τ β : Type*} [DecidableEq α]
  {D : Finset α} {t : α → τ} {w : α → β} {x y : α} {f : α → α}

/-- Only noise slots move. A pair must join different traces and have
a common colour, which includes the matrix entry and noise replicate. -/
def WickPair (t : α → τ) (w : α → β) (D : Finset α) (f : α → α) : Prop :=
  Function.Involutive f ∧ (∀ a, f a ≠ a ↔ a ∈ D) ∧
    (∀ a ∈ D, t (f a) ≠ t a) ∧ ∀ a, w (f a) = w a

omit [DecidableEq α] in
theorem WickPair.image_mem (h : WickPair t w D f) (hx : x ∈ D) : f x ∈ D :=
  (h.2.1 (f x)).mp (h.1.injective.ne ((h.2.1 x).mpr hx))

omit [DecidableEq α] in
theorem WickPair.fixes (h : WickPair t w D f) (hx : x ∉ D) : f x = x :=
  Classical.byContradiction fun hx' => hx ((h.2.1 x).mp hx')

private def toggle (x y : α) (f : α → α) : α → α :=
  f ∘ Equiv.swap x y

private theorem toggle_x (x y : α) (f : α → α) : toggle x y f x = f y := by
  simp [toggle]

private theorem toggle_y (x y : α) (f : α → α) : toggle x y f y = f x := by
  simp [toggle]

private theorem toggle_other {z : α} (hzx : z ≠ x) (hzy : z ≠ y) (f : α → α) :
    toggle x y f z = f z := by simp [toggle, Equiv.swap_apply_of_ne_of_ne hzx hzy]

private theorem toggle_twice (x y : α) (f : α → α) :
    toggle x y (toggle x y f) = f := by
  funext z
  simp [toggle]

private theorem toggle_involutive (hf : Function.Involutive f)
    (h : (f x = y ∧ f y = x) ∨ (f x = x ∧ f y = y)) :
    Function.Involutive (toggle x y f) := by
  intro z
  by_cases hzx : z = x
  · subst z
    rcases h with ⟨hx,hy⟩ | ⟨hx,hy⟩ <;> simp [toggle_x, toggle_y, hx, hy]
  by_cases hzy : z = y
  · subst z
    rcases h with ⟨hx,hy⟩ | ⟨hx,hy⟩ <;> simp [toggle_x, toggle_y, hx, hy]
  have hfx : f z ≠ x := by
    intro h'
    have : z = f x := (hf z).symm.trans (congrArg f h')
    exact h.elim (fun h => hzy (this.trans h.1)) (fun h => hzx (this.trans h.1))
  have hfy : f z ≠ y := by
    intro h'
    have : z = f y := (hf z).symm.trans (congrArg f h')
    exact h.elim (fun h => hzx (this.trans h.2)) (fun h => hzy (this.trans h.2))
  rw [toggle_other hzx hzy, toggle_other hfx hfy, hf z]

private theorem drop_pair (h : WickPair t w D f) (he : f x = y) :
    WickPair t w ((D.erase x).erase y) (toggle x y f) := by
  have hy := show f y = x by rw [← he, h.1 x]
  refine ⟨toggle_involutive h.1 (.inl ⟨he, hy⟩), ?_, ?_, ?_⟩
  · intro z
    by_cases hzx : z = x
    · subst z
      simp [toggle_x, hy]
    by_cases hzy : z = y
    · subst z
      simp [toggle_y, he]
    simp only [mem_erase, hzx, hzy, ne_eq, not_false_eq_true, true_and,
      toggle_other hzx hzy, h.2.1]
  · intro z hz
    obtain ⟨hzy, hz⟩ := mem_erase.mp hz
    obtain ⟨hzx, hz⟩ := mem_erase.mp hz
    rw [toggle_other hzx hzy]
    exact h.2.2.1 z hz
  · intro z
    by_cases hzx : z = x
    · subst z
      rw [toggle_x, hy]
    by_cases hzy : z = y
    · subst z
      rw [toggle_y, he]
    rw [toggle_other hzx hzy, h.2.2.2]

private theorem add_pair (hx : x ∈ D) (hy : y ∈ D)
    (ht : t y ≠ t x) (hw : w y = w x) (h : WickPair t w ((D.erase x).erase y) f) :
    WickPair t w D (toggle x y f) ∧ toggle x y f x = y := by
  have hfx : f x = x := h.fixes (by simp)
  have hfy : f y = y := h.fixes (by simp)
  have hne : y ≠ x := fun e => ht (congrArg t e)
  refine ⟨⟨toggle_involutive h.1 (.inr ⟨hfx, hfy⟩), ?_, ?_, ?_⟩, (toggle_x x y f).trans hfy⟩
  · intro z
    by_cases hzx : z = x
    · subst z
      simp [toggle_x, hfy, hx, hne]
    by_cases hzy : z = y
    · subst z
      simp [toggle_y, hfx, hy, Ne.symm hne]
    rw [toggle_other hzx hzy, h.2.1]
    simp [hzx,hzy]
  · intro z hz
    by_cases hzx : z = x
    · subst z
      rwa [toggle_x, hfy]
    by_cases hzy : z = y
    · subst z
      rw [toggle_y, hfx]
      exact Ne.symm ht
    rw [toggle_other hzx hzy]
    exact h.2.2.1 z (mem_erase.mpr ⟨hzy, mem_erase.mpr ⟨hzx, hz⟩⟩)
  · intro z
    by_cases hzx : z = x
    · subst z
      rw [toggle_x, hfy, hw]
    by_cases hzy : z = y
    · subst z
      rw [toggle_y, hfx, hw]
    rw [toggle_other hzx hzy, h.2.2.2]

variable [Fintype α]

def wickPairs (t : α → τ) (w : α → β) (D : Finset α) : Finset (α → α) :=
  univ.filter (WickPair t w D)

theorem mem_wickPairs : f ∈ wickPairs t w D ↔ WickPair t w D f := by
  simp [wickPairs]

theorem wickPairs_fiber (hx : x ∈ D) (hy : y ∈ D)
    (ht : t y ≠ t x) (hw : w y = w x) :
    ((wickPairs t w D).filter (fun f => f x = y)).card =
      (wickPairs t w ((D.erase x).erase y)).card := by
  refine card_bij' (fun f _ => toggle x y f) (fun f _ => toggle x y f) ?_ ?_
    (fun f _ => toggle_twice x y f) (fun f _ => toggle_twice x y f)
  · intro f hf
    obtain ⟨hf, he⟩ := mem_filter.mp hf
    exact mem_wickPairs.mpr (drop_pair (mem_wickPairs.mp hf) he)
  · intro f hf
    obtain ⟨hf, he⟩ := add_pair hx hy ht hw (mem_wickPairs.mp hf)
    exact mem_filter.mpr ⟨mem_wickPairs.mpr hf, he⟩

end
end GraphClustering.Cycle.Diag
