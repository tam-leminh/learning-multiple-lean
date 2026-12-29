module

public import LocalOverlapBase

/-! Common edges of two embedded simple paths. The arguments include
paths of length zero and treat edges as unordered pairs. -/

@[expose] public section
noncomputable section
namespace GraphClustering.LocalLaw
open Degree Finset

variable {j k n : ℕ}

private theorem sort_eq {a b c d : Fin n} (h : sortEdge a b = sortEdge c d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  simp only [sortEdge, Prod.mk.injEq, min_def, max_def] at h
  split_ifs at h <;> omega

theorem pathEdge_injective (f : Placement j n) : Function.Injective (pathEdge f) := by
  intro i l h
  rcases sort_eq h with h | h
  · exact Fin.castSucc_injective _ (f.injective h.1)
  · have h1 : i.val = l.val + 1 := congrArg Fin.val (f.injective h.1)
    have h2 : i.val + 1 = l.val := congrArg Fin.val (f.injective h.2)
    omega

theorem edges_line (f : Placement j n) :
    edges (line j) f = univ.image (pathEdge f) := by
  rw [edges, line, image_image]
  rfl

theorem edges_line_card (f : Placement j n) : (edges (line j) f).card = j := by
  rw [edges_line, card_image_of_injective _ (pathEdge_injective f), card_univ, Fintype.card_fin]

private theorem endpoints {f : Placement j n} {g : Placement k n} {i : Fin j}
    (h : pathEdge f i ∈ edges (line k) g) :
    ∃ l : Fin k, (f i.castSucc = g l.castSucc ∧ f i.succ = g l.succ) ∨
      (f i.castSucc = g l.succ ∧ f i.succ = g l.castSucc) := by
  rw [edges_line] at h
  obtain ⟨l, _, hl⟩ := mem_image.mp h
  exact ⟨l, sort_eq hl.symm⟩

/-- From the same starting endpoint, a path entirely contained in a second
simple path must agree with its initial segment, including orientation. -/
theorem path_prefix {f : Placement j n} {g : Placement k n}
    (h0 : f 0 = g 0) (he : ∀ i, pathEdge f i ∈ edges (line k) g) :
    ∀ i, ∃ l, (i : Fin (j+1)).val = (l : Fin (k+1)).val ∧ f i = g l := by
  suffices aux : ∀ u : ℕ, ∀ i : Fin (j+1), i.val < u →
      ∃ l : Fin (k+1), i.val = l.val ∧ f i = g l from fun i => aux _ i i.isLt
  intro u
  induction u with
  | zero => intro i hi; omega
  | succ u ih =>
    intro i
    refine Fin.cases (fun _ => ⟨0, rfl, h0⟩) ?_ i
    intro a ha
    change a.val + 1 < u + 1 at ha
    obtain ⟨b, hb, hb'⟩ := ih a.castSucc (show a.val < u from by omega)
    change a.val = b.val at hb
    obtain ⟨l, hl | hl⟩ := endpoints (he a)
    · have heq := g.injective (hb'.symm.trans hl.1)
      rw [heq] at hb
      exact ⟨l.succ, congrArg Nat.succ hb, hl.2⟩
    · have heq := g.injective (hb'.symm.trans hl.1)
      rw [heq] at hb
      change a.val = l.val + 1 at hb
      let c : Fin (j+1) := ⟨l.val, by omega⟩
      have hc : c.val = l.val := rfl
      obtain ⟨d, hd, hd'⟩ := ih c (by omega)
      have heq' : d = l.castSucc := Fin.ext (hd.symm.trans hc)
      rw [heq'] at hd'
      have ho : c.val = a.val + 1 := congrArg Fin.val (f.injective (hd'.trans hl.2.symm))
      omega

private theorem missing_step {f : Placement j n} {g : Placement k n}
    (h : DifferentPaths f g) : ∃ i, pathEdge f i ∉ edges (line k) g := by
  by_contra! hall
  have hp := path_prefix h.1 hall
  obtain ⟨l, hl, hl'⟩ := hp (Fin.last j)
  have hjk : j = k := by
    rw [g.injective (hl'.symm.trans h.2.1)] at hl
    exact hl
  rcases h.2.2 with hn | ⟨a, b, hab, hab'⟩
  · exact hn hjk
  obtain ⟨c, hc, hc'⟩ := hp a
  exact hab' (hc'.trans (congrArg g (Fin.ext (hc.symm.trans hab))))

private def sharedSteps (f : Placement j n) (g : Placement k n) : Finset (Fin j) :=
  univ.filter fun i => pathEdge f i ∈ edges (line k) g

private def starts (f : Placement j n) (g : Placement k n) : Finset (Fin n) :=
  (sharedSteps f g).image fun i => f i.castSucc

private theorem vertex_mem {f : Placement j n} {g : Placement k n} {i : Fin j}
    (h : i ∈ sharedSteps f g) :
    f i.castSucc ∈ pathVertices f ∩ pathVertices g ∧
      f i.succ ∈ pathVertices f ∩ pathVertices g := by
  have hf (u : Fin (j+1)) : f u ∈ pathVertices f := mem_image_of_mem _ (mem_univ _)
  have hg {u : Fin (j+1)} {v : Fin (k+1)} (he : f u = g v) : f u ∈ pathVertices g :=
    mem_image.mpr ⟨_, mem_univ _, he.symm⟩
  obtain ⟨_, he | he⟩ := endpoints (mem_filter.mp h).2 <;>
    exact ⟨mem_inter.mpr ⟨hf _, hg he.1⟩, mem_inter.mpr ⟨hf _, hg he.2⟩⟩

private theorem starts_sub (f : Placement j n) (g : Placement k n) :
    starts f g ⊆ pathVertices f ∩ pathVertices g := by
  intro v hv
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
  exact (vertex_mem hi).1

private theorem starts_card (f : Placement j n) (g : Placement k n) :
    (starts f g).card = (edges (line j) f ∩ edges (line k) g).card := by
  have h : edges (line j) f ∩ edges (line k) g =
      (sharedSteps f g).image (pathEdge f) := by
    rw [edges_line f]
    ext e
    constructor
    · intro he
      obtain ⟨hs, he'⟩ := mem_inter.mp he
      obtain ⟨i, _, rfl⟩ := mem_image.mp hs
      exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, he'⟩, rfl⟩
    · intro he
      obtain ⟨i, hi, rfl⟩ := mem_image.mp he
      exact mem_inter.mpr ⟨mem_image_of_mem _ (mem_univ _), (mem_filter.mp hi).2⟩
  rw [h, card_image_of_injective _ (pathEdge_injective f)]
  exact card_image_of_injective _ (f.injective.comp (Fin.castSucc_injective j))

private theorem pathVertices_card (f : Placement j n) : (pathVertices f).card = j + 1 := by
  rw [pathVertices, card_image_of_injective _ f.injective, card_univ, Fintype.card_fin]

private theorem rank_bound {f : Placement j n} {g : Placement k n} {r : ℕ}
    (h : (starts f g).card + r ≤ (pathVertices f ∩ pathVertices g).card) :
    (pathVertices f ∪ pathVertices g).card + r ≤
      (edges (line j) f ∪ edges (line k) g).card + 2 := by
  have h₁ := card_union_add_card_inter (pathVertices f) (pathVertices g)
  have h₂ := card_union_add_card_inter (edges (line j) f) (edges (line k) g)
  rw [pathVertices_card, pathVertices_card] at h₁
  rw [edges_line_card, edges_line_card, ← starts_card] at h₂
  omega

/-- Shared edges use distinct starting vertices on the first path. At least
one shared vertex is left over, namely the end of the last shared edge. -/
theorem overlap_rank {f : Placement j n} {g : Placement k n} (h : SharesVertex f g) :
    (pathVertices f ∪ pathVertices g).card ≤ (edges (line j) f ∪ edges (line k) g).card + 1 := by
  have hw : ∃ v ∈ pathVertices f ∩ pathVertices g, v ∉ starts f g := by
    by_cases hi : (sharedSteps f g).Nonempty
    · let i := (sharedSteps f g).max' hi
      have him : i ∈ sharedSteps f g := max'_mem _ _
      refine ⟨f i.succ, (vertex_mem him).2, ?_⟩
      intro hv
      obtain ⟨l, hl, hl'⟩ := mem_image.mp hv
      have hlo : l ≤ i := le_max' _ _ hl
      have : l.val = i.val + 1 := congrArg Fin.val (f.injective hl')
      omega
    · obtain ⟨a, b, hab⟩ := h
      refine ⟨f a, mem_inter.mpr ⟨mem_image_of_mem _ (mem_univ a),
        mem_image.mpr ⟨b, mem_univ b, hab.symm⟩⟩, ?_⟩
      simp [starts, not_nonempty_iff_eq_empty.mp hi]
  obtain ⟨v, hv, hv'⟩ := hw
  have hu := card_le_card (insert_subset hv (starts_sub f g))
  rw [card_insert_of_notMem hv'] at hu
  have hh := rank_bound hu
  omega

/-- For distinct paths with the same two endpoints, the first missing
edge and the terminal vertex give two different unused shared vertices. -/
theorem different_rank {f : Placement j n} {g : Placement k n} (h : DifferentPaths f g) :
    (pathVertices f ∪ pathVertices g).card ≤ (edges (line j) f ∪ edges (line k) g).card := by
  obtain ⟨u, hu⟩ := missing_step h
  have hne : (sharedSteps f g)ᶜ.Nonempty :=
    ⟨u, mem_compl.mpr fun hm => hu (mem_filter.mp hm).2⟩
  let i := ((sharedSteps f g)ᶜ).min' hne
  have hi : i ∉ sharedSteps f g := mem_compl.mp (min'_mem _ hne)
  have hv : f i.castSucc ∈ pathVertices f ∩ pathVertices g := by
    by_cases hz : i.val = 0
    · have he : i.castSucc = (0 : Fin (j+1)) := Fin.ext hz
      rw [he]
      exact mem_inter.mpr ⟨mem_image_of_mem _ (mem_univ _),
        mem_image.mpr ⟨0, mem_univ _, h.1.symm⟩⟩
    let l : Fin j := ⟨i.val - 1, by omega⟩
    have hl : l.val + 1 = i.val := by simp [l]; omega
    have hlm : l ∈ sharedSteps f g := by
      by_contra hb
      have : i ≤ l := min'_le _ _ (mem_compl.mpr hb)
      omega
    rw [show i.castSucc = l.succ from Fin.ext hl.symm]
    exact (vertex_mem hlm).2
  have hv' : f i.castSucc ∉ starts f g := by
    intro hm
    obtain ⟨l, hl, hl'⟩ := mem_image.mp hm
    exact hi ((Fin.castSucc_injective _ (f.injective hl')) ▸ hl)
  have hw : f (Fin.last j) ∈ pathVertices f ∩ pathVertices g :=
    mem_inter.mpr ⟨mem_image_of_mem _ (mem_univ _), mem_image.mpr ⟨_, mem_univ _, h.2.1.symm⟩⟩
  have hw' : f (Fin.last j) ∉ insert (f i.castSucc) (starts f g) := by
    intro hm
    rcases mem_insert.mp hm with hm | hm
    · have : j = i.val := congrArg Fin.val (f.injective hm)
      omega
    obtain ⟨l, _, hl⟩ := mem_image.mp hm
    have : l.val = j := congrArg Fin.val (f.injective hl)
    omega
  have hh := card_le_card (insert_subset hw (insert_subset hv (starts_sub f g)))
  rw [card_insert_of_notMem hw', card_insert_of_notMem hv'] at hh
  exact Nat.le_of_add_le_add_right (rank_bound (r := 2) hh)

end GraphClustering.LocalLaw
end
