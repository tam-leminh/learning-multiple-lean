module

public import PathPatternChainWord
public import PathPatternCode

/-! Extract chain words and ordered lists of their uses along a simple path. -/

@[expose] public section
noncomputable section
open Finset

namespace GraphClustering.Path.Pattern.Chain

variable {V : Type*} [Fintype V] [DecidableEq V] {E : Finset (V × V)} {M : Finset V}
    {k N : ℕ} {p : Fin (k+1) ↪ V}

def atStep (p : Fin (k+1) ↪ V) (i : ℕ) : V :=
  p ⟨min i k, by omega⟩

omit [Fintype V] [DecidableEq V] in
theorem atStep_val (p : Fin (k+1) ↪ V) (i : Fin (k+1)) : atStep p i.val = p i := by
  unfold atStep
  congr
  exact min_eq_left (by omega)

theorem segment_word
    (he : ∀ i : Fin k, (p i.castSucc, p i.succ) ∈ E ∨ (p i.succ, p i.castSucc) ∈ E)
    {a b : Fin (k+1)} (h : (a,b) ∈ segments E M p) :
    Word E M (fun i => atStep p (a.val + i)) (b.val-a.val) := by
  obtain ⟨ha,hb,hab,hnext⟩ := mem_segments.mp h
  change a < b at hab
  change a ∈ breaks E M p at ha
  change b ∈ breaks E M p at hb
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Nat.add_zero, atStep_val]
    exact (mem_filter.mp ha).2
  · rw [show a.val + (b.val-a.val) = b.val by omega, atStep_val]
    exact (mem_filter.mp hb).2
  · intro i hi
    let j : Fin k := ⟨a.val+i, by omega⟩
    have hj := he j
    rw [← atStep_val p j.castSucc, ← atStep_val p j.succ] at hj
    rw [← Nat.add_assoc]
    exact hj
  · intro i hi hi' hi''
    let j : Fin (k+1) := ⟨a.val+i, by omega⟩
    have hm : j ∈ breaks E M p := mem_filter.mpr ⟨mem_univ _, by rwa [← atStep_val]⟩
    have hh : b.val ≤ a.val+i := hnext j hm (show a < j by change a.val < a.val+i; omega)
    omega
  · intro i j hi hj he
    have := congrArg Fin.val (p.injective he)
    simp only at this
    omega

def suffix (p : Fin (k+1) ↪ V) (name : V → VertexName) (a d : ℕ) :=
  (List.range d).map fun i => name (atStep p (a + (i+1)))

omit [Fintype V] [DecidableEq V] in
private theorem suffix_add (p : Fin (k+1) ↪ V) (name : V → VertexName) (a d r : ℕ) :
    suffix p name a (d+r) = suffix p name a d ++ suffix p name (a+d) r := by
  simp [suffix, List.range_add, Function.comp_def, Nat.add_assoc]

private theorem ordered_aux (h0 : p 0 ∈ M) (hk : p (Fin.last k) ∈ M)
    (name : V → VertexName)
    (hw : ∀ a b, (a,b) ∈ segments E M p → ∃ u : ChainUse N,
      chainVertices u = suffix p name a.val (b.val-a.val))
    (a : Fin (k+1)) (ha : a ∈ breaks E M p) :
    ∃ l : List (ChainUse N), l.length ≤ ((breaks E M p).filter (a < ·)).card ∧
      l.flatMap chainVertices = suffix p name a.val (k-a.val) := by
  by_cases h : a.val < k
  · let i : Fin k := ⟨a.val,h⟩
    obtain ⟨⟨x,b⟩, hab, hx, hb⟩ := segment_exists (E := E) h0 hk i
    change x ≤ a at hx
    change a < b at hb
    have hm := mem_segments.mp hab
    have he : x = a := hx.eq_or_lt.resolve_right fun hlt => hb.not_ge (hm.2.2.2 a ha hlt)
    subst x
    obtain ⟨u, hu⟩ := hw _ _ hab
    obtain ⟨l, hl, hl'⟩ := ordered_aux h0 hk name hw b hm.2.1
    refine ⟨u :: l, ?_, ?_⟩
    · have hs : ((breaks E M p).filter (b < ·)) ⊂ ((breaks E M p).filter (a < ·)) := by
        refine ⟨?_, ?_⟩
        · intro j hj
          obtain ⟨h1,h2⟩ := mem_filter.mp hj
          exact mem_filter.mpr ⟨h1, hb.trans h2⟩
        · intro hsub
          exact lt_irrefl b (mem_filter.mp (hsub (mem_filter.mpr ⟨hm.2.1,hb⟩))).2
      exact Nat.succ_le_of_lt (hl.trans_lt (card_lt_card hs))
    · rw [List.flatMap_cons, hu, hl', show k - a.val = (b.val-a.val)+(k-b.val) by omega,
        suffix_add, show a.val+(b.val-a.val) = b.val by omega]
  · exact ⟨[], Nat.zero_le _, by simp [suffix, Nat.sub_eq_zero_of_le (not_lt.mp h)]⟩
termination_by k - a.val
decreasing_by omega

theorem ordered (h0 : p 0 ∈ M) (hk : p (Fin.last k) ∈ M)
    (hm : ∀ v, v ∉ M → 2 ≤ degree E v)
    (name : V → VertexName)
    (hw : ∀ a b, (a,b) ∈ segments E M p → ∃ u : ChainUse N,
      chainVertices u = suffix p name a.val (b.val-a.val)) :
    ∃ l : List (ChainUse N), l.length ≤ 2 * rank E + 3 * M.card ∧
      l.flatMap chainVertices = suffix p name 0 k := by
  obtain ⟨l,hl,hh⟩ := ordered_aux h0 hk name hw 0 (by simp [breaks, exceptional,h0])
  exact ⟨l, hl.trans ((card_filter_le ..).trans (breaks_card hm p)), by simpa using hh⟩

end GraphClustering.Path.Pattern.Chain
end
