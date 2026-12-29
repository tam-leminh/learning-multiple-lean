module

public import LocalMarginalSplit

/-! The internal edges are split into the required set and all remaining
unordered pairs, oriented once. Every other edge touching a selected vertex
is in one outside star. -/

@[expose] public section
noncomputable section
open Finset GraphClustering.Degree
open scoped Classical
namespace GraphClustering.LocalLaw

variable {n ℓ : ℕ} {V : Type} [Fintype V] [LinearOrder V] {E : Finset (V × V)}

abbrev Out (n : ℕ) (V : Type) [Fintype V] := Fin (n - Fintype.card V)

def splitVertices (f : V ↪ Fin n) : (V ⊕ Out n V) ≃ Fin n := by
  let c := completeEmbedding f
  have h := Fintype.card_congr c
  rw [Fintype.card_sum, Fintype.card_fin] at h
  have hc : Fintype.card (Out n V) = Fintype.card ↥((Set.range f)ᶜ : Set (Fin n)) := by
    change Fintype.card (Fin (n - Fintype.card V)) = _
    rw [Fintype.card_fin]
    omega
  exact (Equiv.sumCongr (Equiv.refl _) (Fintype.equivOfCardEq hc)).trans c

def outside (f : V ↪ Fin n) (j : Out n V) : Fin n := splitVertices f (.inr j)

omit [LinearOrder V] in
theorem outside_ne (f : V ↪ Fin n) (j : Out n V) (v : V) : outside f j ≠ f v := by
  intro h
  exact Sum.inr_ne_inl ((splitVertices f).injective
    (show splitVertices f (.inr j) = splitVertices f (.inl v) from h))

omit [LinearOrder V] in
theorem outside_inj (f : V ↪ Fin n) : Function.Injective (outside f) :=
  fun _ _ h => Sum.inr.inj ((splitVertices f).injective h)

omit [LinearOrder V] in
theorem vertex_cases (f : V ↪ Fin n) (i : Fin n) :
    (∃ v, f v = i) ∨ ∃ j, outside f j = i := by
  obtain ⟨v|j, h⟩ := (splitVertices f).surjective i
  · exact Or.inl ⟨v,h⟩
  · exact Or.inr ⟨j,h⟩

theorem sortEdge_swap (a b : Fin n) : sortEdge b a = sortEdge a b := by
  simp [sortEdge, min_comm, max_comm]

theorem sortEdge_eq_cases {a b c d : Fin n} (h : sortEdge a b = sortEdge c d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  simp only [sortEdge, Prod.mk.injEq, min_def, max_def] at h
  split_ifs at h <;> omega

theorem incident_sort (a b c : Fin n) :
    ((sortEdge a b).1 = c ∨ (sortEdge a b).2 = c) ↔ (c = a ∨ c = b) := by
  simp only [sortEdge, min_def, max_def]
  split_ifs <;> omega

def missing (E : Finset (V × V)) : Finset (V × V) :=
  univ.filter fun e => e.1 < e.2 ∧ e ∉ E ∧ e.swap ∉ E

def corePairs (E : Finset (V × V)) := E ∪ missing E

omit [Fintype V] [LinearOrder V] in
theorem pair_ne (hE : Simple E) {e : V × V} (he : e ∈ E) : e.1 ≠ e.2 := by
  rintro h
  apply hE e he
  rwa [show e.swap = e by exact Prod.ext h.symm h]

theorem core_simple (hE : Simple E) : Simple (corePairs E) := by
  intro e he he'
  simp only [corePairs, missing, mem_union, mem_filter, mem_univ, true_and, Prod.swap_swap] at he he'
  rcases he with h|h
  · exact he'.elim (hE e h) (fun h' => h'.2.2 h)
  · exact he'.elim h.2.2 (fun h' => h.1.not_gt h'.1)

theorem core_all (E : Finset (V × V)) (i j : V) (h : i ≠ j) :
    (i,j) ∈ corePairs E ∨ (j,i) ∈ corePairs E := by
  simp only [corePairs, missing, mem_union, mem_filter, mem_univ, true_and, Prod.swap]
  rcases lt_or_gt_of_ne h with hi|hi <;> tauto

def coreEdge (f : V ↪ Fin n) (e : V × V) := sortEdge (f e.1) (f e.2)
def starEdge (f : V ↪ Fin n) (p : Out n V × V) := sortEdge (outside f p.1) (f p.2)

abbrev Coords (n : ℕ) (E : Finset (V × V)) :=
  ↥E ⊕ (↥(missing E) ⊕ (Out n V × V))

def coord (E : Finset (V × V)) (f : V ↪ Fin n) : Coords n E → Edge n
  | .inl e => coreEdge f e
  | .inr (.inl e) => coreEdge f e
  | .inr (.inr p) => starEdge f p

theorem core_eq (hE : Simple E) (f : V ↪ Fin n) {a b : V × V}
    (ha : a ∈ corePairs E) (hb : b ∈ corePairs E) (h : coreEdge f a = coreEdge f b) : a = b := by
  rcases sortEdge_eq_cases h with h|h
  · exact Prod.ext (f.injective h.1) (f.injective h.2)
  · have he : a.swap = b := Prod.ext (f.injective h.2) (f.injective h.1)
    exact (core_simple hE a ha (he.symm ▸ hb)).elim

omit [LinearOrder V] in
theorem core_star_ne (f : V ↪ Fin n) (a : V × V) (p : Out n V × V) :
    coreEdge f a ≠ starEdge f p := by
  intro h
  rcases sortEdge_eq_cases h with h|h
  · exact outside_ne f _ _ h.1.symm
  · exact outside_ne f _ _ h.2.symm

omit [LinearOrder V] in
theorem star_inj (f : V ↪ Fin n) : Function.Injective (starEdge f) := by
  intro a b h
  rcases sortEdge_eq_cases h with h|h
  · exact Prod.ext (outside_inj f h.1) (f.injective h.2)
  · exact (outside_ne f _ _ h.1).elim

theorem coord_inj (hE : Simple E) (f : V ↪ Fin n) : Function.Injective (coord E f) := by
  have h₁ (a : ↥E) : a.val ∈ corePairs E := mem_union_left _ a.property
  have h₂ (a : ↥(missing E)) : a.val ∈ corePairs E := mem_union_right _ a.property
  have hne (a : ↥E) (b : ↥(missing E)) : coreEdge f a ≠ coreEdge f b := by
    intro h
    have he := core_eq hE f (h₁ a) (h₂ b) h
    exact (mem_filter.mp b.property).2.2.1 (he ▸ a.property)
  rintro (a|b|p) (c|d|q) h
  · exact congrArg Sum.inl (Subtype.ext (core_eq hE f (h₁ a) (h₁ c) h))
  · exact (hne a d h).elim
  · exact (core_star_ne f _ _ h).elim
  · exact (hne c b h.symm).elim
  · exact congrArg (Sum.inr ∘ Sum.inl) (Subtype.ext (core_eq hE f (h₂ b) (h₂ d) h))
  · exact (core_star_ne f _ _ h).elim
  · exact (core_star_ne f _ _ h.symm).elim
  · exact (core_star_ne f _ _ h.symm).elim
  · exact congrArg (Sum.inr ∘ Sum.inr) (star_inj f h)

end GraphClustering.LocalLaw
end

