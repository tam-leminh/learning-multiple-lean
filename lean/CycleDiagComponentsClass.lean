module

public import CycleDiagComponents

/-! Appendix P, Step 2. Commutation of the two matchings identifies
precisely the factors internal to mean runs and the loops of length two.
A break at either slot is a break at every slot of its component. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
namespace GraphClustering.Cycle.Diag

namespace Pieces

variable {α τ : Type*} {m f : α → α} (p : Pieces m f)

private theorem forward (c : p.C) (i : Fin (p.len c+1)) :
    f (p.slots ⟨c,i,true⟩) =
      if h : i.val < p.len c then p.slots ⟨c,⟨i.val+1,by omega⟩,false⟩
      else if p.loop c then p.slots ⟨c,0,false⟩ else p.slots ⟨c,i,true⟩ := by
  split_ifs with h hl
  · exact p.step c ⟨i.val,h⟩
  · have hi : i = Fin.last (p.len c) := Fin.ext (by simp; omega)
    rw [hi]
    exact p.wrap c hl
  · have hi : i = Fin.last (p.len c) := Fin.ext (by simp; omega)
    rw [hi]
    exact p.last c (by simpa using hl)

private theorem backward (hf : Function.Involutive f) (c : p.C) (i : Fin (p.len c+1)) :
    f (p.slots ⟨c,i,false⟩) =
      if h : 0 < i.val then p.slots ⟨c,⟨i.val-1,by omega⟩,true⟩
      else if p.loop c then p.slots ⟨c,Fin.last (p.len c),true⟩ else p.slots ⟨c,i,false⟩ := by
  split_ifs with h hl
  · let j : Fin (p.len c) := ⟨i.val-1,by omega⟩
    have hi : j.succ = i := Fin.ext (by simp [j]; omega)
    have hh := p.step c j
    rw [hi] at hh
    exact (hf.eq_iff.mp hh).symm
  · have hi : i = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
    rw [hi]
    exact (hf.eq_iff.mp (p.wrap c hl)).symm
  · have hi : i = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
    rw [hi]
    exact p.first c (by simpa using hl)

theorem entry_fixed_iff (hf : Function.Involutive f) (c : p.C) (i : Fin (p.len c+1)) :
    f (p.slots ⟨c,i,false⟩) = p.slots ⟨c,i,false⟩ ↔ p.loop c = false ∧ i = 0 := by
  rw [p.backward hf c i]
  split_ifs with h hl
  · have hi : i ≠ 0 := fun e => by rw [e,Fin.val_zero] at h; omega
    simp [hi]
  · simp [hl]
  · have hi : i = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
    simp [hi,hl]

theorem exit_fixed_iff (c : p.C) (i : Fin (p.len c+1)) :
    f (p.slots ⟨c,i,true⟩) = p.slots ⟨c,i,true⟩ ↔
      p.loop c = false ∧ i = Fin.last (p.len c) := by
  rw [p.forward c i]
  split_ifs with h hl
  · have hi : i ≠ Fin.last (p.len c) := fun e => by rw [e,Fin.val_last] at h; omega
    simp [hi]
  · simp [hl]
  · have hi : i = Fin.last (p.len c) := Fin.ext (by rw [Fin.val_last]; omega)
    simp [hi,hl]

private theorem mate_exit (hm : Function.Involutive m) (c : p.C) (i : Fin (p.len c+1)) :
    m (p.slots ⟨c,i,true⟩) = p.slots ⟨c,i,false⟩ :=
  (hm.eq_iff.mp (p.mate c i)).symm

theorem loop_pos (t : α → τ) (hm : ∀ a, t (m a) = t a)
    (hf : ∀ a, f a ≠ a → t (f a) ≠ t a)
    (c : p.C) (h : p.loop c = true) : 0 < p.len c := by
  by_contra! he
  have hh := p.wrap c h
  rw [show Fin.last (p.len c) = 0 from Fin.ext (by simp; omega)] at hh
  have hn : f (p.slots ⟨c,0,true⟩) ≠ p.slots ⟨c,0,true⟩ := by
    rw [hh]
    simp
  apply hf _ hn
  rw [hh, ← p.mate, hm]

/-- Long paths have at least two factors. Long loops have at least three. -/
def long (c : p.C) : Prop := (p.loop c).toNat < p.len c

private theorem entry_break (hmi : Function.Involutive m) (hfi : Function.Involutive f)
    (c : p.C) (i : Fin (p.len c+1)) :
    p.long c ↔ f (m (p.slots ⟨c,i,false⟩)) ≠ m (f (p.slots ⟨c,i,false⟩)) := by
  rw [p.mate, p.forward, p.backward hfi]
  cases h : p.loop c <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;>
    split_ifs <;> simp [long, h, p.mate, p.mate_exit hmi, Fin.ext_iff] <;> omega

theorem long_iff_break (hmi : Function.Involutive m) (hfi : Function.Involutive f)
    (c : p.C) (i : Fin (p.len c+1)) (b : Bool) :
    p.long c ↔ f (m (p.slots ⟨c,i,b⟩)) ≠ m (f (p.slots ⟨c,i,b⟩)) := by
  rw [p.entry_break hmi hfi c i]
  cases b
  · rfl
  rw [p.mate, p.mate_exit hmi]
  exact not_congr (hmi.eq_iff.symm.trans (by simp [eq_comm]))

end Pieces

end GraphClustering.Cycle.Diag
end
