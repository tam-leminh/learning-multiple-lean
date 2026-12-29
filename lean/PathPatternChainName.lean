module

public import PathPatternChainSplit

/-! Orient a chain by its endpoint labels. An interior vertex can then be
named by the label of the first interior vertex and a zero-based offset. -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace GraphClustering.Path.Pattern.Chain

variable {V : Type*} [Fintype V] [DecidableEq V] {E : Finset (V × V)} {M : Finset V}
    {k l N : ℕ} {f g : ℕ → V} {c : V ↪ Fin N}

private theorem oriented (hf : Word E M f k) (hg : Word E M g l)
    (hcf : c (f 0) < c (f k)) (hcg : c (g 0) < c (g l))
    {i j : ℕ} (hi : 0 < i) (hi' : i < k) (hj : 0 < j) (hj' : j < l)
    (h : f i = g j) :
    i = j ∧ ∀ a ≤ k, f a = g a := by
  obtain ⟨rfl,h⟩ := hf.overlap hg hi hi' hj hj' h
  rcases h with h | ⟨_,h⟩
  · exact h
  rw [h 0 (by omega), h k le_rfl, Nat.sub_zero, Nat.sub_self] at hcf
  exact False.elim (hcf.not_ge hcg.le)

def Interior (E : Finset (V × V)) (M : Finset V) (c : V ↪ Fin N)
    (x : V) (n : ℕ × ℕ) : Prop :=
  ∃ f k i, Word E M f k ∧ c (f 0) < c (f k) ∧ 0 < i ∧ i < k ∧ f i = x ∧
    n = ((c (f 1)).val, i-1)

def name (E : Finset (V × V)) (M : Finset V) (c : V ↪ Fin N) (x : V) : VertexName :=
  if h : ∃ n, Interior E M c x n then .inr h.choose else .inl (c x).val

theorem name_exceptional {x : V} (hx : x ∈ exceptional E M) (c : V ↪ Fin N) :
    name E M c x = .inl (c x).val := by
  apply dite_eq_right
  rintro ⟨n, f, k, i, h, _, hi, hi', rfl, _⟩
  exact h.interior i hi hi' hx

theorem name_interior (h : Word E M f k) (hc : c (f 0) < c (f k))
    {i : ℕ} (hi : 0 < i) (hi' : i < k) :
    name E M c (f i) = .inr ((c (f 1)).val, i-1) := by
  have he : ∃ n, Interior E M c (f i) n := ⟨_,f,k,i,h,hc,hi,hi',rfl,rfl⟩
  rw [name, dite_eq_left he]
  obtain ⟨g,l,j,hg,hcg,hj,hj',hx,hv⟩ := he.choose_spec
  obtain ⟨hij,hh⟩ := oriented h hg hc hcg hi hi' hj hj' hx.symm
  rw [hv, hh 1 (by omega), hij]

theorem name_injective (E : Finset (V × V)) (M : Finset V) (c : V ↪ Fin N) :
    Function.Injective (name E M c) := by
  intro x y he
  unfold name at he
  split at he <;> split at he
  · rename_i hx hy
    have hz := Sum.inr.inj he
    obtain ⟨f,k,i,hf,hcf,hi,hi',rfl,ha⟩ := hx.choose_spec
    obtain ⟨g,l,j,hg,hcg,hj,hj',rfl,hb⟩ := hy.choose_spec
    rw [ha,hb, Prod.mk.injEq] at hz
    have he := c.injective (Fin.ext hz.1)
    have hh := oriented hf hg hcf hcg (by omega) (by omega) (by omega) (by omega) he
    rw [hh.2 i hi'.le, show i = j by omega]
  · contradiction
  · contradiction
  · exact c.injective (Fin.ext (Sum.inl.inj he))

theorem Word.to_use (h : Word E M f k) (c : V ↪ Fin N) (hk : k < N) :
    ∃ u : ChainUse N,
      chainVertices u = (List.range k).map fun i => name E M c (f (i+1)) := by
  have hpos := h.pos
  have hne : k ≠ 0 := by omega
  have he : c (f 0) ≠ c (f k) := fun he =>
    hne (h.simple _ _ le_rfl (by omega) (c.injective he).symm)
  have hr : List.range k = List.range (k-1) ++ [k-1] := by
    rw [← List.range_succ, show (k-1).succ = k by omega]
  rw [hr, List.map_append, List.map_singleton, Nat.sub_add_cancel hpos, name_exceptional h.stop]
  rcases lt_or_gt_of_ne he with hc | hc
  · refine ⟨(c (f k), c (f 1), ⟨k,hk⟩, false), ?_⟩
    simp only [chainVertices, hne, ite_false, Bool.false_eq_true]
    congr 1
    refine List.map_congr_left fun i hi => ?_
    have := List.mem_range.mp hi
    rw [name_interior h hc (by omega) (by omega)]
    simp
  · refine ⟨(c (f k), c (f (k-1)), ⟨k,hk⟩, true), ?_⟩
    simp only [chainVertices, hne, ite_false, ite_true]
    congr 1
    refine List.map_congr_left fun i hi => ?_
    have := List.mem_range.mp hi
    have hr : c (Chain.reverse f k 0) < c (Chain.reverse f k k) := by
      simpa [Chain.reverse] using hc
    have hw := name_interior h.reverse hr (i := k-(i+1)) (by omega) (by omega)
    unfold Chain.reverse at hw
    rw [show k-(k-(i+1)) = i+1 by omega,
      show k-(i+1)-1 = k-2-i by omega] at hw
    exact hw.symm

theorem path_uses {p : Fin (k+1) ↪ V} (h0 : p 0 ∈ M) (hk : p (Fin.last k) ∈ M)
    (hm : ∀ v, v ∉ M → 2 ≤ degree E v)
    (he : ∀ i : Fin k, (p i.castSucc, p i.succ) ∈ E ∨ (p i.succ, p i.castSucc) ∈ E)
    (c : V ↪ Fin N) (hN : k < N) :
    ∃ l : List (ChainUse N), l.length ≤ 2 * rank E + 3 * M.card ∧
      l.flatMap chainVertices = suffix p (name E M c) 0 k := by
  refine ordered h0 hk hm _ ?_
  intro a b h
  exact (segment_word he h).to_use c (by omega)

end GraphClustering.Path.Pattern.Chain
end
