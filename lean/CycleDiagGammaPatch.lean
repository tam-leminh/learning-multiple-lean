module

public import CycleDiagGammaBase
public import CycleDiagWick

/-! Restore the distinguished pairs to a pairing of the four shortened
traces. Restoration is a bijection and preserves the presence of a link
between the two groups of traces. -/

@[expose] public section
noncomputable section
namespace GraphClustering.Cycle.Diag.Marked
open Finset
open scoped Classical

variable {M : ℕ} {k : Fin 4 → Order M} {β : Type*}

/-- Unmarked slots remain after differentiation. -/
def rest (x : Pick k) : Finset (Pts k) := univ.filter fun a => a.2 ≠ x a.1

def Compatible (w : Pts k → β) (x : Pick k) : Prop :=
  ∀ i, w (pt x (partner i)) = w (pt x i)

def Fits (w : Pts k → β) (f : Pts k → Pts k) : Prop :=
  ∀ a, w (f a) = w a

def Survives (w : Pts k → β) (f : Pts k → Pts k) : Prop :=
  Full f ∧ Fits w f ∧ ¬Shared block f

def shortened (w : Pts k → β) (x : Pick k) : Finset (Pts k → Pts k) :=
  (wickPairs Sigma.fst w (rest x)).filter (fun f => ¬Shared block f)

variable {x : Pick k} {w : Pts k → β} {f : Pts k → Pts k}

theorem notMem_rest (x : Pick k) (i : Fin 4) : pt x i ∉ rest x := by
  simp [rest, pt]

private theorem eq_pt {a : Pts k} (ha : a ∉ rest x) : a = pt x a.1 := by
  rcases a with ⟨i,y⟩
  simp only [rest, mem_filter, mem_univ, true_and, ne_eq, not_not] at ha
  exact congrArg (fun t => (⟨i,t⟩ : Pts k)) ha

private def restore (x : Pick k) (f : Pts k → Pts k) (a : Pts k) : Pts k :=
  if a ∈ rest x then f a else pt x (partner a.1)

private def shorten (x : Pick k) (f : Pts k → Pts k) (a : Pts k) : Pts k :=
  if a ∈ rest x then f a else a

private theorem restore_pt (x : Pick k) (f : Pts k → Pts k) : Joins (restore x f) x := by
  intro i
  rw [restore, ite_eq_right (notMem_rest _ _)]
  rfl

private theorem shrink_restore (hf : WickPair Sigma.fst w (rest x) f) :
    shorten x (restore x f) = f := by
  funext a
  by_cases ha : a ∈ rest x
  · simp [shorten, restore, ha]
  · rw [shorten, ite_eq_right ha, hf.fixes ha]

private theorem restore_shrink (hx : Joins f x) : restore x (shorten x f) = f := by
  funext a
  by_cases ha : a ∈ rest x
  · simp [shorten, restore, ha]
  · rw [restore, ite_eq_right ha, ← hx a.1]
    exact congrArg f (eq_pt ha).symm

private theorem restore_full (hf : WickPair Sigma.fst w (rest x) f) :
    Full (restore x f) := by
  constructor
  · intro a
    by_cases ha : a ∈ rest x
    · simp only [restore, ite_eq_left ha, ite_eq_left (hf.image_mem ha), hf.1 a]
    · have he : restore x f a = pt x (partner a.1) := ite_eq_right ha
      rw [he, restore_pt x f (partner a.1), partner_inv, ← eq_pt ha]
  · intro a
    rw [restore]
    split
    · exact hf.2.2.1 a ‹_›
    · exact partner_ne a.1

private theorem restore_fits (hw : Compatible w x) (hf : WickPair Sigma.fst w (rest x) f) :
    Fits w (restore x f) := by
  intro a
  rw [restore]
  split
  · exact hf.2.2.2 a
  · rw [hw a.1, ← eq_pt ‹_›]

private theorem restore_shared (hf : WickPair Sigma.fst w (rest x) f) :
    Shared block (restore x f) ↔ Shared block f := by
  constructor
  · intro h a
    by_cases ha : a ∈ rest x
    · simpa only [restore, ite_eq_left ha] using h a
    · rw [hf.fixes ha]
  · intro h a
    rw [restore]
    split
    · exact h a
    · exact block_partner a.1

private theorem full_shorten (hf : Full f) (hw : Fits w f) (hx : Joins f x) :
    WickPair Sigma.fst w (rest x) (shorten x f) := by
  have him (a : Pts k) (ha : a ∈ rest x) : f a ∈ rest x := by
    by_contra h
    have he : a = pt x (partner (f a).1) := by
      exact (hf.1 a).symm.trans ((congrArg f (eq_pt h)).trans (hx _))
    exact notMem_rest x _ (he ▸ ha)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a
    by_cases ha : a ∈ rest x
    · simp only [shorten, ite_eq_left ha, ite_eq_left (him a ha), hf.1 a]
    · simp [shorten, ha]
  · intro a
    by_cases ha : a ∈ rest x <;> simp [shorten, ha, hf.moved a]
  · intro a ha
    rw [shorten, ite_eq_left ha]
    exact hf.2 a
  · intro a
    rw [shorten]
    split
    · exact hw a
    · rfl

theorem shortened_card (hw : Compatible w x) :
    (shortened w x).card =
      (univ.filter fun f => Survives w f ∧ Joins f x).card := by
  refine card_bij' (fun f _ => restore x f) (fun f _ => shorten x f) ?_ ?_ ?_ ?_
  · intro f hf
    obtain ⟨hs,hc⟩ := mem_filter.mp hf
    have h := mem_wickPairs.mp hs
    exact mem_filter.mpr ⟨mem_univ _, ⟨restore_full h, restore_fits hw h,
      fun he => hc ((restore_shared h).mp he)⟩, restore_pt _ _⟩
  · intro f hf
    obtain ⟨_,⟨h,hw',hc⟩,hx⟩ := mem_filter.mp hf
    have h' := full_shorten h hw' hx
    refine mem_filter.mpr ⟨mem_wickPairs.mpr h', fun he => hc ?_⟩
    simpa only [restore_shrink hx] using (restore_shared h').mpr he
  · intro f hf
    exact shrink_restore (mem_wickPairs.mp (mem_filter.mp hf).1)
  · intro f hf
    exact restore_shrink (mem_filter.mp hf).2.2

theorem fits_compatible (hf : Fits w f) (hx : Joins f x) : Compatible w x := by
  intro i
  rw [← hx i, hf (pt x i)]

end GraphClustering.Cycle.Diag.Marked
end
