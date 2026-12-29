module

public import CycleDiagGammaCancel

/-! The derivatives select four labelled slots. Replacing their
multiplicities by an explicit sum over these slots handles repeated
visits to an entry and coincident choices of the two marked colours. -/

@[expose] public section
noncomputable section
namespace GraphClustering.Cycle.Diag.Marked
open Finset Gamma
open scoped Classical

variable {M : ℕ} {k : Fin 4 → Order M} {β : Type*}

def pins (l m : β) : Fin 4 → β := ![l,l,m,m]

def Aligned (w : Pts k → β) (x : Pick k) (l m : β) : Prop :=
  ∀ i, w (pt x i) = pins l m i

theorem aligned_iff (w : Pts k → β) (x : Pick k) (l m : β) :
    Aligned w x l m ↔ Compatible w x ∧ w (pt x 0) = l ∧ w (pt x 2) = m := by
  constructor
  · intro h
    refine ⟨fun i => ?_, h 0, h 2⟩
    rw [h, h]
    fin_cases i <;> rfl
  · rintro ⟨h,h₀,h₂⟩ i
    fin_cases i
    · exact h₀
    · exact (h 0).trans h₀
    · exact h₂
    · exact (h 2).trans h₂

variable [DecidableEq β]

def occ (w : Pts k → β) (i : Fin 4) (l : β) :=
  (univ.filter fun y => w ⟨i,y⟩ = l).card

theorem freq_rest (w : Pts k → β) (x : Pick k) (i : Fin 4) (l : β) :
    freq (rest x) w i l = Multi.lower (occ w i) (w (pt x i)) l := by
  let S := univ.filter fun y => w ⟨i,y⟩ = l
  have he : (S.erase (x i)).card = freq (rest x) w i l := by
    unfold freq
    refine card_bij (fun y _ => (⟨i,y⟩ : Pts k)) ?_ ?_ ?_
    · intro y hy
      obtain ⟨hne, hy⟩ := mem_erase.mp hy
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hne⟩, rfl, (mem_filter.mp hy).2⟩
    · intro y _ z _ h
      exact eq_of_heq (Sigma.mk.inj h).2
    · rintro ⟨j,y⟩ hy
      obtain ⟨ha,hj,hb⟩ := mem_filter.mp hy
      change j = i at hj
      subst j
      exact ⟨y, mem_erase.mpr ⟨(mem_filter.mp ha).2, mem_filter.mpr ⟨mem_univ _,hb⟩⟩, rfl⟩
  rw [← he, Multi.lower]
  by_cases h : l = w (pt x i)
  · have hx : x i ∈ S := mem_filter.mpr ⟨mem_univ _, h.symm⟩
    rw [card_erase_of_mem hx, h, Function.update_self]
    simp only [S, occ, h]
  · have hx : x i ∉ S := fun hx => h (mem_filter.mp hx).2.symm
    rw [erase_eq_of_notMem hx, Function.update_of_ne h]
    rfl

theorem freq_aligned {w : Pts k → β} {x : Pick k} {l m : β} {a b : Pair β}
    (hw : occ w = table a b) (hx : Aligned w x l m) :
    freq (rest x) w = table (markPair a l) (markPair b m) := by
  funext i y
  rw [freq_rest, hw, hx i]
  fin_cases i <;> rfl

theorem count_aligned (w : Pts k → β) (l m : β) :
    ∏ i, occ w i (pins l m i) = ∑ x : Pick k, if Aligned w x l m then 1 else 0 := by
  let F (i : Fin 4) (y : Slot (k i).val) : ℕ := if w ⟨i,y⟩ = pins l m i then 1 else 0
  have ho (i : Fin 4) : occ w i (pins l m i) = ∑ y, F i y := by
    simp [F, occ]
  simp only [ho]
  rw [Fintype.prod_sum (κ := fun i => Slot (k i).val) F]
  refine sum_congr rfl fun x _ => ?_
  unfold F
  rw [Fintype.prod_boole]
  by_cases h : Aligned w x l m
  · rw [ite_eq_left h]
    exact ite_eq_left h
  · rw [ite_eq_right h]
    exact ite_eq_right h

variable [Fintype β]

theorem count_pins (w : Pts k → β) (a b : Pair β) (hw : occ w = table a b) (l m : β) :
    a.1.counts l * a.2.counts l * (b.1.counts m * b.2.counts m) *
      linkedCount (markPair a l) (markPair b m) =
    ∑ x : Pick k, if Aligned w x l m then (shortened w x).card else 0 := by
  have he := count_aligned w l m
  rw [hw] at he
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one] at he
  change a.1.counts l * (a.2.counts l * (b.1.counts m * b.2.counts m)) = _ at he
  rw [mul_assoc (a.1.counts l), he, sum_mul]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : Aligned w x l m
  · rw [ite_eq_left hx, one_mul, ite_eq_left hx, linkedCount_eq w x _ _ (freq_aligned hw hx)]
  · simp [hx]

end GraphClustering.Cycle.Diag.Marked
end
