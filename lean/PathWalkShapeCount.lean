module
public import PathWalkShapeImage

/-! Cardinality of one walk-pattern class, with a prescribed vertex
for a deletion moment. -/

@[expose] public section
noncomputable section
namespace GraphClustering.Path.Walk
open Degree Finset
open scoped Classical

variable {K n L : ℕ} {p : Fin K → Seg n L} {o : Option (Fin n)} {a : Mask K}

/-- Grow a set across a crossing edge until it contains every used site. -/
theorem Connected.verts_le (h : Connected p o a) :
    (verts p o).card ≤ (edges p o a).card + 1 := by
  by_cases hn : (verts p o).Nonempty
  swap
  · simp [not_nonempty_iff_eq_empty.mp hn]
  obtain ⟨x,hx⟩ := hn
  let inside (s : Finset (Fin n)) := (edges p o a).filter fun e => e.1 ∈ s ∧ e.2 ∈ s
  let A := univ.filter fun s : Finset (Fin n) => x ∈ s ∧ s.card ≤ (inside s).card + 1
  have hA : A.Nonempty := ⟨{x}, by simp [A]⟩
  obtain ⟨s, hs, hm⟩ := exists_max_image A Finset.card hA
  obtain ⟨_, hs, hb⟩ := mem_filter.mp hs
  have hclose : ∀ e ∈ edges p o a, e.1 ∈ s ↔ e.2 ∈ s := by
    intro e he
    by_contra hne
    obtain ⟨v,hv,hu,hw⟩ : ∃ v ∉ s, e.1 ∈ insert v s ∧ e.2 ∈ insert v s := by
      by_cases h₁ : e.1 ∈ s
      · have h₂ : e.2 ∉ s := fun h₂ => hne (iff_of_true h₁ h₂)
        exact ⟨e.2,h₂,mem_insert_of_mem h₁,mem_insert_self ..⟩
      · have h₂ : e.2 ∈ s := Classical.byContradiction fun h₂ => hne (iff_of_false h₁ h₂)
        exact ⟨e.1,h₁,mem_insert_self ..,mem_insert_of_mem h₂⟩
    have hi : inside s ⊂ inside (insert v s) := by
      refine ⟨?_, ?_⟩
      · intro z hz
        obtain ⟨h1,h2,h3⟩ := mem_filter.mp hz
        exact mem_filter.mpr ⟨h1,mem_insert_of_mem h2,mem_insert_of_mem h3⟩
      intro hle
      obtain ⟨_,h₁,h₂⟩ := mem_filter.mp (hle (mem_filter.mpr ⟨he,hu,hw⟩))
      exact hne (iff_of_true h₁ h₂)
    have ht := card_lt_card hi
    have hm' : insert v s ∈ A := by
      refine mem_filter.mpr ⟨mem_univ _, mem_insert_of_mem hs, ?_⟩
      rw [card_insert_of_notMem hv]
      omega
    have hh := hm _ hm'
    rw [card_insert_of_notMem hv] at hh
    omega
  have hv : verts p o ⊆ s := fun v hv => (h (· ∈ s) hclose x hx v hv).mp hs
  exact (card_le_card hv).trans
    (hb.trans (Nat.add_le_add_right (card_le_card (filter_subset ..)) 1))

theorem excess_le (p : Fin K → Seg n L) (o : Option (Fin n)) (a : Mask K) (hK : 0 < K) :
    excess p o a ≤ (edges p o a).card := by
  let j : Fin K := ⟨0,hK⟩
  have hx : (p j).2 0 ∈ verts p o :=
    mem_union_right _ (mem_biUnion.mpr ⟨j, mem_univ _, mem_image_of_mem _ (mem_univ _)⟩)
  have hh := card_pos.mpr (show (verts p o).Nonempty from ⟨_,hx⟩)
  unfold excess
  omega

/-- A placement is determined by the labels on the support away from
the optional root, whose image is fixed. -/
theorem same_card_free (p : Fin K → Seg n L) (o : Option (Fin n)) :
    (univ.filter fun q => Same p q o).card ≤ n ^ ((verts p o).card - o.toFinset.card) := by
  let S := univ.filter fun q => Same p q o
  let T := verts p o \ o.toFinset
  have hh (q : S) : Same p q.val o := (mem_filter.mp q.property).2
  choose σ hσ hq using fun q : S => hh q
  let code (q : S) (v : T) := σ q v.val
  have hinj : Function.Injective code := by
    intro q r he
    apply Subtype.ext
    funext j
    apply seg_eq_of_list
    rw [← hq q j, ← hq r j]
    congr 1
    funext i
    let v := (p j).2 i
    have hv : v ∈ verts p o :=
      mem_union_right _ (mem_biUnion.mpr ⟨j, mem_univ _, mem_image_of_mem _ (mem_univ i)⟩)
    by_cases ho : v ∈ o.toFinset
    · exact (hσ q v ho).trans (hσ r v ho).symm
    · exact congrFun he ⟨v,mem_sdiff.mpr ⟨hv,ho⟩⟩
  have ht : T.card = (verts p o).card - o.toFinset.card :=
    card_sdiff_of_subset (subset_union_left)
  have hc := Fintype.card_le_of_injective code hinj
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, Fintype.card_coe, ht] at hc
  exact hc

/-- With a free root there are at most n^(e+1-g) placements. Prescribing
the label at the root reduces this to n^(e-g). -/
theorem same_card (p : Fin K → Seg n L) (o : Option (Fin n)) (a : Mask K)
    (hc : Connected p o a) :
    (univ.filter fun q => Same p q o).card ≤
      n ^ (((edges p o a).card + (if o.isSome then 0 else 1)) - excess p o a) := by
  have h := hc.verts_le
  have hh : (verts p o).card - o.toFinset.card =
      (edges p o a).card + (if o.isSome then 0 else 1) - excess p o a := by
    unfold excess
    cases o <;> simp <;> omega
  rw [← hh]
  exact same_card_free p o

end GraphClustering.Path.Walk
end
