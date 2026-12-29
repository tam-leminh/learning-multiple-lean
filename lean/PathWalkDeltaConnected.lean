module

public import PathWalkDelta

/-! The linked segments form a connected walk, even if some have
length zero. A deleted vertex either occurs on it or is attached by
one of the selected endpoint incidences. -/

@[expose] public section
noncomputable section
namespace GraphClustering.Path.Walk
open Degree Finset
open scoped Classical

variable {j n L : ℕ} {p : Fin (j+1) → Seg n L} {o : Option (Fin n)} {a : Mask (j+1)}

private theorem edge_iff {P : Fin n → Prop} {v w : Fin n}
    (h : P (edge v w).1 ↔ P (edge v w).2) : P v ↔ P w := by
  rcases le_total v w with hv|hw
  · simpa only [edge, min_eq_left hv, max_eq_right hv] using h
  · simpa only [edge, min_eq_right hw, max_eq_left hw] using h.symm

private theorem segment_iff {P : Fin n → Prop}
    (he : ∀ e ∈ edges p o a, P e.1 ↔ P e.2) (k : Fin (j+1))
    (t : Fin ((p k).1.val+1)) : P (start (p k)) ↔ P ((p k).2 t) := by
  induction t using Fin.induction with
  | zero => rfl
  | succ t ih =>
    have hs : step (p k) t ∈ edges p o a :=
      mem_union_left _ (mem_biUnion.mpr ⟨k, mem_univ _, mem_image_of_mem _ (mem_univ t)⟩)
    exact ih.trans (edge_iff (he _ hs))

theorem Linked.iff_path (h : Linked p) {P : Fin n → Prop}
    (he : ∀ e ∈ edges p o a, P e.1 ↔ P e.2) (k : Fin (j+1))
    (t : Fin ((p k).1.val+1)) : P (start (p 0)) ↔ P ((p k).2 t) := by
  refine Iff.trans ?_ (segment_iff he k t)
  clear t
  induction k using Fin.induction with
  | zero => rfl
  | succ k ih =>
    rw [← h k]
    exact ih.trans (segment_iff he k.castSucc (Fin.last _))

theorem Linked.connected (h : Linked p)
    (ha : ∀ v ∈ o.toFinset, (∃ k, hit (p k) v) ∨ a.Nonempty) :
    Connected p o a := by
  intro P he
  have hpath := h.iff_path he
  have hvertex (v : Fin n) (hv : v ∈ verts p o) : P (start (p 0)) ↔ P v := by
    rcases mem_union.mp hv with ho|hw
    · rcases ha v ho with ⟨k,t,rfl⟩|⟨⟨k,b⟩,hb⟩
      · exact hpath k t
      · have he' : edge v (side (p k) b) ∈ edges p o a :=
          mem_union_right _ (mem_biUnion.mpr ⟨v, ho, mem_image_of_mem _ hb⟩)
        refine Iff.trans ?_ (edge_iff (he _ he')).symm
        cases b
        · exact hpath k 0
        · exact hpath k (Fin.last _)
    · obtain ⟨k,_,hk⟩ := mem_biUnion.mp hw
      obtain ⟨t,_,rfl⟩ := mem_image.mp hk
      exact hpath k t
  exact fun v hv w hw => (hvertex v hv).symm.trans (hvertex w hw)

theorem Linked.good_none (h : Linked p) : Good p none ∅ := by
  refine ⟨h.connected ?_, ?_⟩
  · simp
  · simp [extra]

theorem selected_present (p : Fin (j+1) → Seg n L) (i : Fin n) (g : Graph n)
    (e : Edge n) (he : e ∈ extra p (some i) (selected p i g)) : g e = true := by
  obtain ⟨v,hv,hv'⟩ := mem_biUnion.mp he
  obtain rfl : v = i := by simpa using hv
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hv'
  unfold selected at hz
  split at hz
  · simp at hz
  · exact (mem_filter.mp hz).2

theorem indicator_selected (p : Fin (j+1) → Seg n L) (i : Fin n) (g : Graph n) :
    indicator g p (some i) (selected p i g) = 1 := by
  exact prod_eq_one fun e he => by rw [selected_present p i g e he]; rfl

theorem Linked.good_selected (h : Linked p) {g : Graph n} (hg : Upper g) (i : Fin n)
    (ha : (∃ k, hit (p k) i) ∨ (selected p i g).Nonempty) :
    Good p (some i) (selected p i g) := by
  refine ⟨h.connected ?_, fun e he => hg _ _ (selected_present p i g e he)⟩
  intro v hv
  obtain rfl : v = i := by simpa using hv
  exact ha

end GraphClustering.Path.Walk
end
