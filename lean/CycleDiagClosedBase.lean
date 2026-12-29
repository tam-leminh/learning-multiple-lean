module

public import CycleDiag
public import CyclePairPartner

/-! Appendix P. An unbroken trace matches a single other trace in both
orientations of the matching. Its partner has the same order and is also
unbroken. Both traces can therefore be separated from the other traces. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
namespace GraphClustering.Cycle.Diag
open Finset

variable {M : ℕ} {τ : Type*} {k : τ → Order M} {mix : Bool} {f : Pts k → Pts k}
  {i j : τ}

def Unbroken {k : τ → Order M} (f : Pts k → Pts k) (i : τ) : Prop :=
  ¬ ∃ x c, Break k f c ⟨i,x⟩

theorem Unbroken.comm (hi : Unbroken f i) (x : Slot (k i).val) (c : Bool) :
    f (mate k c ⟨i,x⟩) = mate k c (f ⟨i,x⟩) :=
  not_not.mp fun h => hi ⟨x,c,h⟩

theorem unbroken_pair (hv : Valid k mix f) (hi : Unbroken f i) :
    ∃ j, j ≠ i ∧ Unbroken f j ∧ k i = k j ∧
      (∀ x, (f ⟨i,x⟩).1 = j) ∧ (∀ x, (f ⟨j,x⟩).1 = i) ∧
      ∃ e : Slot (k i).val ≃ Slot (k j).val,
        (∀ x, f ⟨i,x⟩ = ⟨j,e x⟩) ∧ (∀ y, f ⟨j,y⟩ = ⟨i,e.symm y⟩) ∧
        (∀ x, e (rowMate x) = rowMate (e x)) ∧
        (∀ x, e (colMate x) = colMate (e x)) := by
  obtain ⟨j,hk,e,he,hr,hc⟩ := completePair_partner
    (order := fun a => (k a).val) (f := fun x : Slot (k i).val => f ⟨i,x⟩)
    (fun _ _ h => sigma_mk_injective (β := fun a => Slot (k a).val)
      (i := i) (hv.inv.injective h))
    (fun x => hi.comm x false) (fun x => hi.comm x true)
  have he' (y : Slot (k j).val) : f ⟨j,y⟩ = ⟨i,e.symm y⟩ := by
    have hh := he (e.symm y)
    rw [e.apply_symm_apply] at hh
    rw [← hh, hv.inv]
  have hji : j ≠ i := by
    obtain ⟨x,hx⟩ := hv.noise i
    have h := hv.cross _ hx
    rw [he] at h
    exact h
  refine ⟨j,hji,?_,Subtype.ext hk,fun x => congrArg Sigma.fst (he x),
    fun x => congrArg Sigma.fst (he' x),e,he,he',hr,hc⟩
  rintro ⟨x,c,hc'⟩
  apply hc'
  have hh := hi.comm (e.symm x) c
  rw [he, e.apply_symm_apply] at hh
  rw [he', ← hh, hv.inv]

theorem unbroken_partner (hv : Valid k mix f) (hi : Unbroken f i) :
    ∃! j, ∀ x, (f ⟨i,x⟩).1 = j := by
  obtain ⟨j,_,_,_,hj,_⟩ := unbroken_pair hv hi
  exact ⟨j,hj,fun _ h => (h (0,false)).symm.trans (hj _)⟩

theorem Unbroken.partner (hi : Unbroken f i) (hv : Valid k mix f)
    (x : Slot (k i).val) :
    (f ⟨i,x⟩).1 ≠ i ∧ Unbroken f (f ⟨i,x⟩).1 ∧ k i = k (f ⟨i,x⟩).1 ∧
      (∀ y, (f ⟨i,y⟩).1 = (f ⟨i,x⟩).1) ∧
      (∀ y, (f ⟨(f ⟨i,x⟩).1,y⟩).1 = i) := by
  obtain ⟨j,hji,hj,hk,h₁,h₂,_⟩ := unbroken_pair hv hi
  rw [h₁]
  exact ⟨hji,hj,hk,h₁,h₂⟩

theorem Valid.mixed_residual (hv : Valid k true f) : Residual k f := by
  intro i
  by_contra h
  obtain ⟨x,hx⟩ := hv.mean rfl i
  exact (Unbroken.partner h hv x).1 (congrArg Sigma.fst hx)

/-- The broken and unbroken traces form separate subfamilies. -/
theorem Valid.unbroken_iff (hv : Valid k mix f) (a : Pts k) :
    Unbroken f (f a).1 ↔ Unbroken f a.1 := by
  have h (b : Pts k) (hb : Unbroken f b.1) : Unbroken f (f b).1 :=
    (hb.partner hv b.2).2.1
  exact ⟨fun hu => hv.inv a ▸ h (f a) hu, h a⟩

theorem Valid.break_iff (hv : Valid k mix f) (a : Pts k) :
    (∃ x c, Break k f c ⟨(f a).1,x⟩) ↔ (∃ x c, Break k f c ⟨a.1,x⟩) :=
  not_iff_not.mp (hv.unbroken_iff a)

/-- A chosen closed pair is invariant and its complement is invariant as well. -/
theorem unbroken_separate (hv : Valid k mix f) (hi : Unbroken f i)
    (hj : ∀ x, (f ⟨i,x⟩).1 = j) (a : Pts k) :
    ((f a).1 = i ∨ (f a).1 = j) ↔ (a.1 = i ∨ a.1 = j) := by
  obtain ⟨u,_,_,_,hu,hu',_⟩ := unbroken_pair hv hi
  have he := (hj (0,false)).symm.trans (hu _)
  subst j
  have h (b : Pts k) (hb : b.1 = i ∨ b.1 = u) : (f b).1 = i ∨ (f b).1 = u := by
    rcases b with ⟨v,x⟩
    change v = i ∨ v = u at hb
    rcases hb with rfl | rfl
    · exact Or.inr (hu x)
    · exact Or.inl (hu' x)
  exact ⟨fun ha => hv.inv a ▸ h (f a) ha, h a⟩

/-- If there are just two traces an unbroken first trace also forces
the second to be unbroken, of equal order, and on the same replicate. -/
theorem bool_unbroken {k : Bool → Order M} {f : Pts k → Pts k}
    (hv : Valid k mix f) (hi : Unbroken f false) :
    k false = k true ∧ Unbroken f true ∧ (∀ x, (f ⟨false,x⟩).1 = true) ∧
      (∀ y, (f ⟨true,y⟩).1 = false) := by
  obtain ⟨j,hji,hj,hk,h₁,h₂,_⟩ := unbroken_pair hv hi
  cases j
  · exact False.elim (hji rfl)
  · exact ⟨hk,hj,h₁,h₂⟩

theorem bool_unbroken_shared {σ : Type*} {s : Bool → σ} {k : Bool → Order M}
    {f : Pts k → Pts k} (hv : Valid k mix f) (hi : Unbroken f false) (hs : Shared s f) :
    s false = s true := by
  have h := hs ⟨false,0,false⟩
  rw [(bool_unbroken hv hi).2.2.1] at h
  exact h.symm

end GraphClustering.Cycle.Diag
end

