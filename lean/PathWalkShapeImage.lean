module
public import PathWalkShape

/-! A relabeling preserves the number of vertices, edges and cycles in
a union of paths, also when different edges are identified by the mask. -/

@[expose] public section
noncomputable section
namespace GraphClustering.Path.Walk
open Degree Finset
open scoped Classical

variable {K n L : ℕ} {p q : Fin K → Seg n L} {o : Option (Fin n)}

/-- Relabeling a segment preserves the index of every step. -/
def relabelSeg (σ : Equiv.Perm (Fin n)) (s : Seg n L) : Seg n L :=
  ⟨s.1, s.2.trans σ.toEmbedding⟩

theorem seg_eq_of_list {s t : Seg n L} (h : List.ofFn s.2 = List.ofFn t.2) : s = t := by
  obtain ⟨j, f⟩ := s
  obtain ⟨l, g⟩ := t
  have hj : j = l := Fin.ext (by simpa using congrArg List.length h)
  subst l
  have he : f = g := by
    apply Function.Embedding.ext
    exact congrFun (List.ofFn_injective h)
  rw [he]

theorem Same.relabel (h : Same p q o) : ∃ σ : Equiv.Perm (Fin n),
    (∀ v ∈ o.toFinset, σ v = v) ∧ ∀ k, relabelSeg σ (p k) = q k := by
  obtain ⟨σ,hσ,h⟩ := h
  exact ⟨σ,hσ, fun k => seg_eq_of_list (h k)⟩

def relabelEdge (σ : Equiv.Perm (Fin n)) (e : Edge n) : Edge n :=
  edge (σ e.1) (σ e.2)

theorem relabelEdge_edge (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    relabelEdge σ (edge i j) = edge (σ i) (σ j) := by
  rcases le_total i j with h|h
  · simp [relabelEdge, edge, min_eq_left h, max_eq_right h]
  · simp [relabelEdge, edge, min_eq_right h, max_eq_left h, min_comm (σ j), max_comm (σ j)]

theorem relabelSeg_side (σ : Equiv.Perm (Fin n)) (s : Seg n L) (b : Bool) :
    side (relabelSeg σ s) b = σ (side s b) := by
  cases b <;> rfl

theorem relabelSeg_step (σ : Equiv.Perm (Fin n)) (s : Seg n L) (j : Fin s.1.val) :
    relabelEdge σ (step s j) = step (relabelSeg σ s) j :=
  relabelEdge_edge σ _ _

variable {σ : Equiv.Perm (Fin n)}

theorem verts_image (hσ : ∀ v ∈ o.toFinset, σ v = v)
    (hp : ∀ k, relabelSeg σ (p k) = q k) :
    (verts p o).image σ = verts q o := by
  have hi : o.toFinset.image σ = o.toFinset := by
    rw [image_congr (g := id) hσ, image_id]
  rw [verts, verts, image_union, hi, biUnion_image]
  refine congrArg (o.toFinset ∪ ·) (biUnion_congr rfl fun j _ => ?_)
  rw [← hp j, image_image]
  rfl

theorem traversed_image (hp : ∀ k, relabelSeg σ (p k) = q k) :
    (traversed p).image (relabelEdge σ) = traversed q := by
  rw [traversed, traversed, biUnion_image]
  refine biUnion_congr rfl fun j _ => ?_
  rw [← hp j, image_image]
  exact image_congr fun i _ => relabelSeg_step σ (p j) i

theorem extra_image (hσ : ∀ v ∈ o.toFinset, σ v = v)
    (hp : ∀ k, relabelSeg σ (p k) = q k) (a : Mask K) :
    (extra p o a).image (relabelEdge σ) = extra q o a := by
  rw [extra, extra, biUnion_image]
  refine biUnion_congr rfl fun i hi => ?_
  rw [image_image]
  refine image_congr fun z _ => ?_
  simp only [Function.comp_apply, relabelEdge_edge, hσ i hi, ← hp, relabelSeg_side]

theorem edges_image (hσ : ∀ v ∈ o.toFinset, σ v = v)
    (hp : ∀ k, relabelSeg σ (p k) = q k) (a : Mask K) :
    (edges p o a).image (relabelEdge σ) = edges q o a := by
  rw [edges, image_union, traversed_image hp, extra_image hσ hp]
  rfl

theorem Same.verts_card (h : Same p q o) : (verts p o).card = (verts q o).card := by
  obtain ⟨σ,hσ,hp⟩ := h.relabel
  rw [← verts_image hσ hp, card_image_of_injective _ σ.injective]

private theorem edges_le (h : Same p q o) (a : Mask K) :
    (edges q o a).card ≤ (edges p o a).card := by
  obtain ⟨_,hσ,hp⟩ := h.relabel
  rw [← edges_image hσ hp a]
  exact card_image_le

theorem Same.edges_card (h : Same p q o) (a : Mask K) :
    (edges p o a).card = (edges q o a).card :=
  le_antisymm (edges_le h.symm a) (edges_le h a)

theorem Same.excess_eq (h : Same p q o) (a : Mask K) :
    excess p o a = excess q o a := by
  rw [excess, excess, h.edges_card a, h.verts_card]

end GraphClustering.Path.Walk
end
