module

public import PathPatternChainWord

/-! Count distinct directed segments in the whole union by their first
edges. Distinct uses along different paths can share a segment. -/

@[expose] public section
noncomputable section
open Finset

namespace GraphClustering.Path.Pattern.Chain

variable {V : Type*} [Fintype V] [DecidableEq V] {E : Finset (V × V)} {M : Finset V}

/-- All orientations of an edge that leave a breakpoint. -/
def exits (E : Finset (V × V)) (M : Finset V) :=
  E.filter (fun e => e.1 ∈ exceptional E M) ∪
    (E.filter fun e => e.2 ∈ exceptional E M).image Prod.swap

theorem exits_card (hm : ∀ v, v ∉ M → 2 ≤ degree E v) :
    (exits E M).card ≤ 6 * rank E + 6 * M.card := by
  refine le_trans ?_ (exceptional_degrees hm)
  unfold exits degree
  refine (card_union_le _ _).trans ?_
  refine (Nat.add_le_add_left card_image_le _).trans ?_
  rw [card_filter, card_filter, ← sum_add_distrib, sum_comm (s := exceptional E M)]
  refine sum_le_sum fun e _ => ?_
  rw [sum_add_distrib, sum_ite_eq, sum_ite_eq]

theorem Word.mem_exits {f : ℕ → V} {k : ℕ} (h : Word E M f k) :
    (f 0, f 1) ∈ exits E M := by
  rcases h.step 0 h.pos with he | he
  · exact mem_union_left _ (mem_filter.mpr ⟨he,h.start⟩)
  · exact mem_union_right _ (mem_image.mpr ⟨(f 1,f 0), mem_filter.mpr ⟨he,h.start⟩,rfl⟩)

/-- The bound applies to any selection containing at most one copy of
each directed chain. It therefore also applies to a selection with one
orientation per undirected chain, including parallel chains. -/
theorem distinct_chains {X : Type*} [Fintype X] {f : X → ℕ → V} {k : X → ℕ}
    (hm : ∀ v, v ∉ M → 2 ≤ degree E v) (h : ∀ x, Word E M (f x) (k x))
    (hd : ∀ x y, k x = k y → (∀ a ≤ k x, f x a = f y a) → x = y) :
    Fintype.card X ≤ 6 * rank E + 6 * M.card := by
  rw [← card_univ]
  refine le_trans ?_ (exits_card hm)
  refine card_le_card_of_injOn (fun x => (f x 0, f x 1)) (fun x _ => (h x).mem_exits) ?_
  intro x _ y _ he
  obtain ⟨h₀,h₁⟩ := Prod.mk.inj he
  obtain ⟨hk,hw⟩ := (h x).of_first_edge (h y) h₀ h₁
  exact hd x y hk hw

end GraphClustering.Path.Pattern.Chain
end
