module

public import PathPatternCostGraph

/-! Appendix N, Lean Lemma 18. Every vertex of the union outside the path
endpoints and the extra marks lies on two different incident edges. -/

@[expose] public section
noncomputable section
open Finset

namespace GraphClustering.Path.Pattern

variable {V J : Type*} [DecidableEq V] {E : Finset (V × V)}

private theorem two_edges {x v y : V} (hxy : x ≠ y)
    (h₁ : (x,v) ∈ E ∨ (v,x) ∈ E) (h₂ : (v,y) ∈ E ∨ (y,v) ∈ E) :
    2 ≤ degree E v := by
  obtain ⟨a, ha, hx⟩ : ∃ a ∈ E, a = (x,v) ∨ a = (v,x) := by
    rcases h₁ with h | h
    · exact ⟨_, h, .inl rfl⟩
    · exact ⟨_, h, .inr rfl⟩
  obtain ⟨b, hb, hy⟩ : ∃ b ∈ E, b = (v,y) ∨ b = (y,v) := by
    rcases h₂ with h | h
    · exact ⟨_, h, .inl rfl⟩
    · exact ⟨_, h, .inr rfl⟩
  have hab : a ≠ b := by
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      simp only [ne_eq, Prod.mk.injEq] <;> grind
  have hs : ({a,b} : Finset (V × V)) ⊆ E := insert_subset ha (singleton_subset_iff.mpr hb)
  unfold degree
  refine le_trans ?_ (sum_le_sum_of_subset hs)
  rw [sum_pair hab]
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp <;> omega

/-- Simple paths use at least two edges at an interior vertex, regardless
of the directions chosen to represent those edges in the union. -/
theorem degree_interior {k : ℕ} (p : Fin (k+1) ↪ V)
    (he : ∀ i : Fin k, (p i.castSucc, p i.succ) ∈ E ∨ (p i.succ, p i.castSucc) ∈ E)
    (l : Fin (k+1)) (h0 : l ≠ 0) (hk : l ≠ Fin.last k) : 2 ≤ degree E (p l) := by
  have hl : l.val ≠ k := fun h => hk (Fin.ext h)
  have hzero : l.val ≠ 0 := fun h => h0 (Fin.ext h)
  let i : Fin k := ⟨l.val - 1, by omega⟩
  let j : Fin k := ⟨l.val, by omega⟩
  have hi : i.succ = l := by apply Fin.ext; simp [i]; omega
  have hj : j.castSucc = l := by apply Fin.ext; rfl
  have hne : i.castSucc ≠ j.succ := by
    intro h
    have hv := congrArg Fin.val h
    simp [i, j] at hv
  apply two_edges (p.injective.ne hne)
  · simpa only [hi] using he i
  · simpa only [hj] using he j

variable [Fintype J] {L : J → ℕ} {P : Finset V}
    {p : ∀ j, Fin (L j + 1) ↪ V}

/-- Include designated marks P, for instance the root of a deletion,
and the endpoints of each simple path, even a path of length zero. -/
def sites (P : Finset V) (p : ∀ j, Fin (L j + 1) ↪ V) : Finset V :=
  P ∪ univ.image (fun j => p j 0) ∪ univ.image (fun j => p j (Fin.last (L j)))

theorem sites_card (P : Finset V) (p : ∀ j, Fin (L j + 1) ↪ V) :
    (sites P p).card ≤ P.card + 2 * Fintype.card J := by
  unfold sites
  rw [two_mul, ← add_assoc]
  refine (card_union_le _ _).trans (Nat.add_le_add ?_ (card_image_le.trans_eq card_univ))
  exact (card_union_le _ _).trans (Nat.add_le_add_left (card_image_le.trans_eq card_univ) _)

/-- Every site outside the marks has degree at least two. -/
theorem degree_unmarked
    (he : ∀ j, ∀ i : Fin (L j), (p j i.castSucc, p j i.succ) ∈ E ∨
      (p j i.succ, p j i.castSucc) ∈ E)
    (hcov : ∀ v, v ∈ P ∨ ∃ j i, p j i = v) : ∀ v, v ∉ sites P p → 2 ≤ degree E v := by
  intro v hv
  simp only [sites, mem_union, mem_image, mem_univ, true_and, not_or, not_exists] at hv
  obtain ⟨j, i, rfl⟩ := (hcov v).resolve_left hv.1.1
  apply degree_interior _ (he j)
  · exact fun h => hv.1.2 j (congrArg (p j) h.symm)
  · exact fun h => hv.2 j (congrArg (p j) h.symm)

end GraphClustering.Path.Pattern
end
