module

public import PathWalkBase

/-! Restrict a placed tuple of simple paths to the union of its visited
vertices, including the optional marked vertex. The placement back into
the full graph is the subtype embedding. -/

@[expose] public section
noncomputable section
namespace GraphClustering.Path.Walk.Cost
open Degree Finset
open scoped Classical

variable {K n L : ℕ} {p : Fin K → Seg n L} {o : Option (Fin n)}
  {a : Mask K}

abbrev V (p : Fin K → Seg n L) (o : Option (Fin n)) := ↥(verts p o)

def place (p : Fin K → Seg n L) (o : Option (Fin n)) : V p o ↪ Fin n :=
  ⟨Subtype.val, Subtype.val_injective⟩

def raw (e : V p o × V p o) : Edge n := (e.1.val, e.2.val)

theorem raw_inj : Function.Injective (raw (p := p) (o := o)) := by
  intro e e' h
  exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))

def support (p : Fin K → Seg n L) (o : Option (Fin n)) (a : Mask K) :
    Finset (V p o × V p o) :=
  univ.filter (fun e => raw e ∈ edges p o a)

def marks (p : Fin K → Seg n L) (o : Option (Fin n)) : Finset (V p o) :=
  univ.filter (fun v => v.val ∈ o.toFinset ∪ ends p)

def added (p : Fin K → Seg n L) (o : Option (Fin n)) (a : Mask K) :
    Finset ↥(support p o a) :=
  univ.filter (fun e => raw e.val ∈ extra p o a)

theorem mem_support (e : V p o × V p o) :
    e ∈ support p o a ↔ raw e ∈ edges p o a := by simp [support]

theorem mem_marks (v : V p o) :
    v ∈ marks p o ↔ v.val ∈ o.toFinset ∨ v.val ∈ ends p := by simp [marks]

theorem mem_added (e : ↥(support p o a)) :
    e ∈ added p o a ↔ raw e.val ∈ extra p o a := by simp [added]

theorem mem_path (p : Fin K → Seg n L) (o : Option (Fin n))
    (k : Fin K) (i : Fin ((p k).1.val+1)) :
    (p k).2 i ∈ verts p o :=
  mem_union_right _ (mem_biUnion.mpr ⟨k, mem_univ _, mem_image_of_mem _ (mem_univ i)⟩)

theorem endpoints (p : Fin K → Seg n L) (o : Option (Fin n)) :
    ends p ⊆ verts p o := by
  intro v hv
  obtain ⟨⟨k,b⟩,_,rfl⟩ := mem_image.mp hv
  cases b
  · exact mem_path p o k 0
  · exact mem_path p o k (Fin.last _)

theorem end_marked (p : Fin K → Seg n L) (o : Option (Fin n)) :
    ends p ⊆ (marks p o).image (place p o) := by
  intro v hv
  exact mem_image.mpr ⟨⟨v, endpoints p o hv⟩, (mem_marks _).mpr (.inr hv), rfl⟩

theorem marks_card (p : Fin K → Seg n L) (o : Option (Fin n)) :
    (marks p o).card ≤ 1 + 2 * K := by
  have he : (ends p).card ≤ 2*K := by
    refine card_image_le.trans ?_
    simp [mul_comm]
  have ho : o.toFinset.card ≤ 1 := by cases o <;> simp
  have hm : (marks p o).image (place p o) ⊆ o.toFinset ∪ ends p := by
    intro v hv
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
    exact mem_union.mpr ((mem_marks _).mp hu)
  rw [← card_image_of_injective _ (place p o).injective]
  exact (card_le_card hm).trans ((card_union_le _ _).trans (Nat.add_le_add ho he))

theorem edge_order (v w : Fin n) :
    edge v w = (v,w) ∨ edge v w = (w,v) := by
  rcases le_total v w with h | h
  · exact .inl (by simp [edge, min_eq_left h, max_eq_right h])
  · exact .inr (by simp [edge, min_eq_right h, max_eq_left h])

theorem step_lt (s : Seg n L) (i : Fin s.1.val) : (step s i).1 < (step s i).2 := by
  have h : s.2 i.castSucc ≠ s.2 i.succ := s.2.injective.ne (by
    intro h
    have := congrArg Fin.val h
    simp at this)
  rcases h.lt_or_gt with h | h
  · simpa [step, edge, min_eq_left h.le, max_eq_right h.le]
  · simpa [step, edge, min_eq_right h.le, max_eq_left h.le]

theorem edges_lt (hp : Good p o a) (e : Edge n) (he : e ∈ edges p o a) : e.1 < e.2 := by
  rcases mem_union.mp he with h | h
  · obtain ⟨k, _, hk⟩ := mem_biUnion.mp h
    obtain ⟨i, _, rfl⟩ := mem_image.mp hk
    exact step_lt _ _
  · exact hp.2 _ h

theorem support_lt (hp : Good p o a) (e) (he : e ∈ support p o a) :
    place p o e.1 < place p o e.2 := edges_lt hp _ ((mem_support _).mp he)

theorem edge_vertices {e : Edge n} (he : e ∈ edges p o a) :
    e.1 ∈ verts p o ∧ e.2 ∈ verts p o := by
  rcases mem_union.mp he with h | h
  · obtain ⟨k, _, hk⟩ := mem_biUnion.mp h
    obtain ⟨i, _, rfl⟩ := mem_image.mp hk
    unfold step
    rcases edge_order ((p k).2 i.castSucc) ((p k).2 i.succ) with h | h <;>
      rw [h] <;> exact ⟨mem_path _ _ _ _, mem_path _ _ _ _⟩
  · obtain ⟨v, hv, hm⟩ := mem_biUnion.mp h
    obtain ⟨z, _, rfl⟩ := mem_image.mp hm
    have hv' : v ∈ verts p o := mem_union_left _ hv
    have hu := endpoints p o (mem_image_of_mem _ (mem_univ z))
    rcases edge_order v (side (p z.1) z.2) with h | h
    · rw [h]
      exact ⟨hv', hu⟩
    · rw [h]
      exact ⟨hu, hv'⟩

def liftEdge (e : Edge n) (he : e ∈ edges p o a) : ↥(support p o a) :=
  ⟨(⟨e.1, (edge_vertices he).1⟩, ⟨e.2, (edge_vertices he).2⟩),
    (mem_support _).mpr he⟩

theorem support_image (p : Fin K → Seg n L) (o : Option (Fin n)) (a : Mask K) :
    (support p o a).image raw = edges p o a := by
  ext e
  constructor
  · intro h
    obtain ⟨e', he', rfl⟩ := mem_image.mp h
    exact (mem_support _).mp he'
  · intro h
    exact mem_image.mpr ⟨_, (liftEdge e h).property, rfl⟩

theorem support_card (p : Fin K → Seg n L) (o : Option (Fin n)) (a : Mask K) :
    (support p o a).card = (edges p o a).card := by
  rw [← support_image, card_image_of_injective _ raw_inj]

theorem rank_support (p : Fin K → Seg n L) (o : Option (Fin n)) (a : Mask K) :
    Pattern.rank (support p o a) = excess p o a := by
  rw [Pattern.rank, support_card, Fintype.card_coe]
  rfl

end GraphClustering.Path.Walk.Cost
end
