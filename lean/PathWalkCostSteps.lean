module

public import PathWalkCostSupport

/-! The placement preserves the simple paths, the marked sites, the
connected cuts, and every occurrence of a traversal of an edge. -/

@[expose] public section
noncomputable section
namespace GraphClustering.Path.Walk.Cost
open Degree Finset
open scoped Classical

variable {K n L : ℕ} {p : Fin K → Seg n L} {o : Option (Fin n)}
  {a : Mask K}

def path (p : Fin K → Seg n L) (o : Option (Fin n)) (k : Fin K) :
    Fin ((p k).1.val+1) ↪ V p o :=
  ⟨fun i => ⟨(p k).2 i, mem_path p o k i⟩,
    fun _ _ h => (p k).2.injective (congrArg Subtype.val h)⟩

theorem coverage (p : Fin K → Seg n L) (o : Option (Fin n)) (v : V p o) :
    v.val ∈ o.toFinset ∨ ∃ k i, path p o k i = v := by
  rcases mem_union.mp v.property with h | h
  · exact .inl h
  obtain ⟨k,_,hk⟩ := mem_biUnion.mp h
  obtain ⟨i,_,hi⟩ := mem_image.mp hk
  exact .inr ⟨k, i, Subtype.ext hi⟩

theorem step_mem (p : Fin K → Seg n L) (o : Option (Fin n)) (a : Mask K)
    (k : Fin K) (i : Fin (p k).1.val) :
    step (p k) i ∈ edges p o a :=
  mem_union_left _ (mem_biUnion.mpr ⟨k, mem_univ _, mem_image_of_mem _ (mem_univ i)⟩)

theorem path_edge (p : Fin K → Seg n L) (o : Option (Fin n)) (a : Mask K)
    (k : Fin K) (i : Fin (p k).1.val) :
    (path p o k i.castSucc, path p o k i.succ) ∈ support p o a ∨
    (path p o k i.succ, path p o k i.castSucc) ∈ support p o a := by
  have he := step_mem p o a k i
  unfold step at he
  rcases edge_order ((p k).2 i.castSucc) ((p k).2 i.succ) with h | h
  · rw [h] at he
    exact .inl ((mem_support _).mpr he)
  · rw [h] at he
    exact .inr ((mem_support _).mpr he)

theorem connected (hK : 0 < K) (hp : Good p o a) : CutConnected univ (support p o a) := by
  refine ⟨⟨path p o ⟨0, hK⟩ 0, mem_univ _⟩, fun _ _ => ⟨mem_univ _, mem_univ _⟩, ?_⟩
  intro s hs hne
  by_contra h
  let P (v : Fin n) := v ∈ s.image (place p o)
  have hm (v : V p o) : P v.val ↔ v ∈ s := by
    constructor
    · intro hv
      obtain ⟨u,hu,huv⟩ := mem_image.mp hv
      exact (show u = v from Subtype.ext huv) ▸ hu
    · exact fun hv => mem_image_of_mem (place p o) hv
  have he (e : Edge n) (he : e ∈ edges p o a) : P e.1 ↔ P e.2 := by
    let u := liftEdge e he
    have hx : ¬ ((u.val.1 ∈ s ∧ u.val.2 ∉ s) ∨ (u.val.2 ∈ s ∧ u.val.1 ∉ s)) :=
      fun hu => h ⟨_, u.property, hu⟩
    exact (hm u.val.1).trans ((show u.val.1 ∈ s ↔ u.val.2 ∈ s by tauto).trans
      (hm u.val.2).symm)
  obtain ⟨v,hv⟩ := hne
  apply hs.2
  intro w _
  exact (hm w).mp ((hp.1 P he _ v.property _ w.property).mp ((hm v).mpr hv))

theorem unmarked_degree (p : Fin K → Seg n L) (o : Option (Fin n)) (a : Mask K)
    (v : V p o) (hv : v ∉ marks p o) : 2 ≤ Pattern.degree (support p o a) v := by
  obtain ⟨k, i, rfl⟩ := (coverage p o v).resolve_left
    (fun h => hv ((mem_marks _).mpr (.inl h)))
  apply Pattern.degree_interior (path p o k) (path_edge p o a k) i
  · intro h
    subst i
    exact hv ((mem_marks _).mpr (.inr (mem_image.mpr ⟨(k,false), mem_univ _, rfl⟩)))
  · intro h
    subst i
    exact hv ((mem_marks _).mpr (.inr (mem_image.mpr ⟨(k,true), mem_univ _, rfl⟩)))

end GraphClustering.Path.Walk.Cost
end
