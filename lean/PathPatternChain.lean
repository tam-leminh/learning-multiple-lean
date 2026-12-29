module

public import PathPatternCostPaths

/-! Appendix N, Lean Lemma 18, Step 3. Split a simple path at the marked
vertices and at every vertex of degree different from two in the union. -/

@[expose] public section
noncomputable section
open Finset

namespace GraphClustering.Path.Pattern.Chain

variable {V : Type*} [Fintype V] [DecidableEq V] {E : Finset (V × V)} {M : Finset V}
    {k : ℕ} {p : Fin (k+1) ↪ V}

def breaks (E : Finset (V × V)) (M : Finset V) (p : Fin (k+1) ↪ V) : Finset (Fin (k+1)) :=
  univ.filter fun i => p i ∈ exceptional E M

def segments (E : Finset (V × V)) (M : Finset V) (p : Fin (k+1) ↪ V) :
    Finset (Fin (k+1) × Fin (k+1)) :=
  ((breaks E M p) ×ˢ (breaks E M p)).filter fun a =>
    a.1 < a.2 ∧ ∀ i ∈ breaks E M p, a.1 < i → a.2 ≤ i

theorem breaks_card (hm : ∀ v, v ∉ M → 2 ≤ degree E v) (p : Fin (k+1) ↪ V) :
    (breaks E M p).card ≤ 2 * rank E + 3 * M.card := by
  refine le_trans ?_ (exceptional_card hm)
  rw [← card_map p]
  exact card_le_card (by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hv
    exact (mem_filter.mp hi).2)

theorem mem_segments {a : Fin (k+1) × Fin (k+1)} :
    a ∈ segments E M p ↔ a.1 ∈ breaks E M p ∧ a.2 ∈ breaks E M p ∧
      a.1 < a.2 ∧ ∀ i ∈ breaks E M p, a.1 < i → a.2 ≤ i := by
  simp [segments, and_assoc]

/-- A pair of consecutive breakpoints is determined by any one of the
edges in its interval. The edge index is its left endpoint. -/
theorem segment_unique {a b : Fin (k+1) × Fin (k+1)}
    (ha : a ∈ segments E M p) (hb : b ∈ segments E M p)
    {i : Fin (k+1)} (ha' : a.1 ≤ i ∧ i < a.2) (hb' : b.1 ≤ i ∧ i < b.2) :
    a = b := by
  obtain ⟨ha₁, ha₂, hl, h₁⟩ := mem_segments.mp ha
  obtain ⟨hb₁, hb₂, hr, h₂⟩ := mem_segments.mp hb
  have h : a.1 = b.1 := by
    rcases lt_trichotomy a.1 b.1 with h | h | h
    · exact False.elim (ha'.2.not_ge ((h₁ _ hb₁ h).trans hb'.1))
    · exact h
    · exact False.elim (hb'.2.not_ge ((h₂ _ ha₁ h).trans ha'.1))
  exact Prod.ext h (le_antisymm (h₁ _ hb₂ (h.symm ▸ hr)) (h₂ _ ha₂ (h ▸ hl)))

/-- Every edge is covered, including edges incident to another breakpoint. -/
theorem segment_exists (h0 : p 0 ∈ M) (hk : p (Fin.last k) ∈ M) (i : Fin k) :
    ∃ a ∈ segments E M p, a.1 ≤ i.castSucc ∧ i.castSucc < a.2 := by
  let S := breaks E M p
  let L := S.filter (· ≤ i.castSucc)
  let R := S.filter (i.castSucc < ·)
  have hL : L.Nonempty := ⟨0, by simp [L, S, breaks, exceptional, h0]⟩
  have hR : R.Nonempty := ⟨Fin.last k, by simp [R, S, breaks, exceptional, hk]⟩
  obtain ⟨hl, hl'⟩ := mem_filter.mp (max'_mem L hL)
  obtain ⟨hr, hr'⟩ := mem_filter.mp (min'_mem R hR)
  refine ⟨(L.max' hL, R.min' hR), mem_segments.mpr ⟨hl, hr,
    lt_of_le_of_lt hl' hr', ?_⟩, hl', hr'⟩
  intro j hj h
  apply min'_le
  refine mem_filter.mpr ⟨hj, lt_of_not_ge ?_⟩
  intro hji
  exact h.not_ge (le_max' L j (mem_filter.mpr ⟨hj, hji⟩))

theorem segments_card_le (E : Finset (V × V)) (M : Finset V) (p : Fin (k+1) ↪ V) :
    (segments E M p).card ≤ (breaks E M p).card := by
  refine card_le_card_of_injOn Prod.fst (fun _ hx => (mem_segments.mp hx).1) ?_
  intro a ha b hb he
  have hl := (mem_segments.mp ha).2.2.1
  have hr := (mem_segments.mp hb).2.2.1
  exact segment_unique ha hb ⟨le_rfl, hl⟩ ⟨he.ge, he.symm ▸ hr⟩

theorem segments_card (hm : ∀ v, v ∉ M → 2 ≤ degree E v) (p : Fin (k+1) ↪ V) :
    (segments E M p).card ≤ 2 * rank E + 3 * M.card :=
  (segments_card_le ..).trans (breaks_card hm p)

end GraphClustering.Path.Pattern.Chain
end
