module

public import PathWalkShape
public import PathWalkCostSteps
public import Mathlib.Logic.Equiv.Fintype

/-! Lemma 18, Step 3. Keep one representative of each orbit of the
simultaneous permutation action. A common expanded code determines the
orbit, including the position of the prescribed vertex when present. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
namespace GraphClustering.Path.Walk
open Finset
open scoped Classical

variable {K n L : ℕ} {p q : Fin K → Seg n L} {o : Option (Fin n)} {a : Mask K}

namespace Counting

/-- One representative for each good placement up to relabeling. -/
structure Representatives (s : Finset (Fin K → Seg n L)) (o : Option (Fin n))
    (a : Mask K) : Prop where
  good : ∀ p ∈ s, Good p o a
  unique : ∀ p ∈ s, ∀ q ∈ s, Same p q o → p = q
  cover : ∀ q, Good q o a → ∃ p ∈ s, Same p q o

theorem representatives_exist (o : Option (Fin n)) (a : Mask K) :
    ∃ s : Finset (Fin K → Seg n L), Representatives s o a := by
  let F := univ.filter fun s : Finset (Fin K → Seg n L) =>
    (∀ p ∈ s, Good p o a) ∧ (∀ p ∈ s, ∀ q ∈ s, Same p q o → p = q)
  have hn : F.Nonempty := ⟨∅, by simp [F]⟩
  obtain ⟨s,hs,hmax⟩ := exists_max_image F Finset.card hn
  obtain ⟨hg,hu⟩ := (mem_filter.mp hs).2
  refine ⟨s, hg, hu, ?_⟩
  intro q hq
  by_contra! h
  have hq' : q ∉ s := fun hq' => h q hq' (same_refl q o)
  have hm : insert q s ∈ F := by
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact hq
      · exact hg _ hx
    · intro x hx y hy hxy
      rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
      · rfl
      · exact False.elim (h _ hy' hxy.symm)
      · exact False.elim (h _ hx' hxy)
      · exact hu _ hx' _ hy' hxy
  have := hmax _ hm
  rw [card_insert_of_notMem hq'] at this
  omega

def rootVertex (p : Fin K → Seg n L) (o : Option (Fin n))
    (v : Fin n) (hv : v ∈ o.toFinset) : verts p o :=
  ⟨v, mem_union_left _ hv⟩

/-- The added incidences are already fixed by the mask. One extra name
therefore suffices to identify the root in addition to the ordered paths. -/
def Recognized (p : Fin K → Seg n L) (o : Option (Fin n))
    (d : Pattern.Expanded K (1 + 2*K)) : Prop :=
  ∃ f : verts p o ↪ Pattern.VertexName,
    (∀ j, List.ofFn (fun i => f (Cost.path p o j i)) = d.1 j) ∧
    ∀ v (hv : v ∈ o.toFinset),
      f (rootVertex p o v hv) = Sum.inl (d.2 ⟨0,by omega⟩).1

private theorem extend_names {S T : Finset (Fin n)}
    (f : S ↪ Pattern.VertexName) (g : T ↪ Pattern.VertexName) :
    ∃ σ : Equiv.Perm (Fin n), ∀ x : S, ∀ y : T, f x = g y → σ x.val = y.val := by
  let R := {a : S × T // f a.1 = g a.2}
  let left (a : R) := a.val.1.val
  let right (a : R) := a.val.2.val
  have hl : Function.Injective left := by
    intro a b h
    have hx : a.val.1 = b.val.1 := Subtype.ext h
    exact Subtype.ext (Prod.ext hx (g.injective
      (a.property.symm.trans ((congrArg f hx).trans b.property))))
  have hr : Function.Injective right := by
    intro a b h
    have hy : a.val.2 = b.val.2 := Subtype.ext h
    exact Subtype.ext (Prod.ext (f.injective
      (a.property.trans ((congrArg g hy).trans b.property.symm))) hy)
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair left right hl hr
  exact ⟨σ, fun x y h => hσ ⟨(x,y),h⟩⟩

theorem Recognized.same {d : Pattern.Expanded K (1 + 2*K)}
    (hp : Recognized p o d) (hq : Recognized q o d) : Same p q o := by
  obtain ⟨f,hf,hf'⟩ := hp
  obtain ⟨g,hg,hg'⟩ := hq
  obtain ⟨σ,hσ⟩ := extend_names f g
  refine ⟨σ, fun v hv => hσ _ _ ((hf' v hv).trans (hg' v hv).symm), ?_⟩
  intro j
  have h := (hf j).trans (hg j).symm
  apply List.ext_getElem
  · simpa using congrArg List.length h
  intro i hi hi'
  have hi₁ : i < (p j).1.val + 1 := by simpa using hi
  have hi₂ : i < (q j).1.val + 1 := by simpa using hi'
  have hname := List.getElem_of_eq h (i := i) (by simpa using hi₁)
  simp only [List.getElem_ofFn] at hname ⊢
  exact hσ (Cost.path p o j ⟨i,hi₁⟩) (Cost.path q o j ⟨i,hi₂⟩) hname

variable {s : Finset (Fin K → Seg n L)}

/-- Read a representative from a code. A malformed code may decode to
the supplied default, and imposes no condition on the representative set. -/
def read (s : Finset (Fin K → Seg n L)) (o : Option (Fin n)) (p₀ : Fin K → Seg n L)
    (d : Pattern.Expanded K (1 + 2*K)) : Fin K → Seg n L :=
  if h : ∃ p ∈ s, Recognized p o d then h.choose else p₀

theorem Representatives.read_eq (hs : Representatives s o a) (p₀ : Fin K → Seg n L)
    {d : Pattern.Expanded K (1 + 2*K)} (hp : p ∈ s) (hd : Recognized p o d) :
    read s o p₀ d = p := by
  have he : ∃ p ∈ s, Recognized p o d := ⟨p,hp,hd⟩
  rw [read, dite_eq_left he]
  exact hs.unique _ he.choose_spec.1 p hp (he.choose_spec.2.same hd)

end Counting
end GraphClustering.Path.Walk
end
