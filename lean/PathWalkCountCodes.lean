module

public import PathWalkCountShape

/-! Appendix N, Lean Lemma 18. Compile each representative into the suppression
code on its occupied vertices. The optional root is recorded even if no
path passes through it, so a mask of endpoints unambiguously fixes the
added incidences. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
namespace GraphClustering.Path.Walk.Counting
open Finset
open scoped Classical

variable {K n L : ℕ} {p : Fin K → Seg n L} {o : Option (Fin n)} {a : Mask K}

variable {s : Finset (Fin K → Seg n L)} {C : ℝ}

private def roots (p : Fin K → Seg n L) (o : Option (Fin n)) : Finset (Cost.V p o) :=
  univ.filter fun v => v.val ∈ o.toFinset

private theorem roots_card (p : Fin K → Seg n L) (o : Option (Fin n)) :
    (roots p o).card ≤ 1 := by
  have ho : o.toFinset.card ≤ 1 := by cases o <;> simp
  exact (card_le_card_of_injOn (s := roots p o) (t := o.toFinset) Subtype.val
    (fun _ hv => (mem_filter.mp hv).2) Subtype.val_injective.injOn).trans ho

private theorem root_label {N : ℕ} (hN : 0 < N) (p : Fin K → Seg n L)
    (o : Option (Fin n)) (c : Cost.V p o ↪ Fin N) :
    ∃ x : Fin N, ∀ v (hv : v ∈ o.toFinset), c (rootVertex p o v hv) = x := by
  cases o with
  | none => exact ⟨⟨0,hN⟩, by simp⟩
  | some i =>
    refine ⟨c (rootVertex p (some i) i (by simp)), ?_⟩
    intro v hv
    have : v = i := by simpa using hv
    subst v
    rfl

theorem Representatives.suppression (hs : Representatives s o a) (p₀ : Fin K → Seg n L)
    (hp : p ∈ s) :
    Pattern.HasSuppression K (1 + 2*K) (read s o p₀) p (total p) (excess p o a) := by
  have hcov (v : Cost.V p o) : v ∈ roots p o ∨ ∃ j i, Cost.path p o j i = v :=
    (Cost.coverage p o v).imp_left (fun hv => mem_filter.mpr ⟨mem_univ _,hv⟩)
  rw [← Cost.rank_support]
  refine Pattern.suppression_of_simple_paths (read s o p₀) (Cost.path p o)
    (Nat.add_le_add_right (roots_card p o) _) hcov (Cost.path_edge p o a) ?_
  intro c _ name hname
  have hN : 0 < Pattern.alphabet K (1+2*K) (total p) :=
    lt_of_lt_of_le (by omega) (Pattern.alphabet_space _ _ _)
  obtain ⟨x,hx⟩ := root_label hN p o c
  refine ⟨fun _ => (x,x,x), hs.read_eq p₀ hp ⟨name, fun _ => rfl, ?_⟩⟩
  intro v hv
  have hr : rootVertex p o v hv ∈ roots p o := mem_filter.mpr ⟨mem_univ _,hv⟩
  exact (hname _ (mem_union_left _ (mem_union_left _ hr))).trans
    (congrArg (fun j => Sum.inl j.val) (hx v hv))

/-- Uniform local count for a fixed mask, with no coding assumptions. -/
theorem Representatives.counts (hs : Representatives s o a)
    (hC : (K:ℝ) + ((1+2*K : ℕ) : ℝ) + 2 ≤ C) :
    PatternCounts C (Pattern.codeRank K (1+2*K)) K L s total
      (fun p => (edges p o a).card) (fun p => excess p o a) := by
  by_cases h : s.Nonempty
  · obtain ⟨p₀,_⟩ := h
    refine Pattern.counts_of_suppression (read s o p₀) hC (fun _ => hs.suppression p₀)
      (fun p _ => ?_) (fun p _ => ?_)
    · exact (Pattern.traversal_bounds (p := Cost.path p o) (Cost.path_edge p o a)
        (fun j => Nat.le_of_lt_succ (p j).1.isLt)).1
    · rw [← Cost.support_card]
      exact (Pattern.traversal_bounds (p := Cost.path p o) (Cost.path_edge p o a)
        (fun j => Nat.le_of_lt_succ (p j).1.isLt)).2
  · rw [not_nonempty_iff_eq_empty.mp h]
    have hc : 0 ≤ C := le_trans (by positivity) hC
    refine ⟨by simp, by simp, fun t g => ?_⟩
    simp only [filter_empty, card_empty, Nat.cast_zero]
    positivity

end GraphClustering.Path.Walk.Counting
end
