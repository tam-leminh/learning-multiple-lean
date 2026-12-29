module

public import CycleDiagBlockRotate

/-! The matching carries a maximal block to a maximal block. Inside the
block it either preserves the forward order or reverses the entire list. -/

@[expose] public section
noncomputable section
namespace GraphClustering.Cycle.Diag.Cut

variable {M : ℕ} {τ : Type*} {k : τ → Order M} {mix d e : Bool}
    {f : Pts k → Pts k} {X Y : ℕ → Pts k} {l m : ℕ}

/-- X is read at positions 0 through l-1. Direction false means forward. -/
structure Run (f : Pts k → Pts k) (d : Bool) (X : ℕ → Pts k) (l : ℕ) : Prop where
  pos : 0 < l
  first : broken f (!d) (X 0)
  last : broken f d (X (l-1))
  inner : ∀ i, i+1 < l → ¬broken f d (X i) ∧ turn d (X i) = X (i+1)

theorem Run.incoming (h : Run f d X l) {i : ℕ} (hi : i < l) :
    broken f (!d) (X i) ↔ i = 0 := by
  cases i with
  | zero => exact iff_of_true h.first rfl
  | succ i =>
    obtain ⟨hn,ht⟩ := h.inner i hi
    rw [← ht, broken_turn]
    exact iff_of_false hn (by omega)

theorem Run.outgoing (h : Run f d X l) {i : ℕ} (hi : i < l) :
    broken f d (X i) ↔ i = l-1 := by
  by_cases hlast : i = l-1
  · subst i
    exact iff_of_true h.last rfl
  exact iff_of_false (h.inner i (by omega)).1 hlast

theorem Run.reverse (h : Run f d X l) : Run f (!d) (fun i => X (l-1-i)) l := by
  refine ⟨h.pos, ?_, ?_, ?_⟩
  · simpa using h.last
  · simpa using h.first
  intro i hi
  let j := l-1-(i+1)
  obtain ⟨hn,ht⟩ := h.inner j (by unfold j; omega)
  have he : l-1-i = j+1 := by unfold j; omega
  rw [he, ← ht, broken_turn, turn_inv]
  exact ⟨hn,rfl⟩

private theorem color_flip (d : Bool) (a : Pts k) :
    color d (turn d a) = !color d a := by
  simp only [color, turn_bit]
  cases d <;> simp

private theorem color_opposite {a b : Pts k} (hc : color d a = color e b) :
    color (!d) a = color (!e) b := by
  have hh (z : Bool) (x : Pts k) : color (!z) x = !color z x := by
    cases z <;> simp [color]
  rw [hh,hh,hc]

private theorem follows (h : Run f d X l) {i : ℕ} (hi : i+1 < l)
    (hc : color d (X i) = color e (f (X i))) :
    turn e (f (X i)) = f (X (i+1)) := by
  obtain ⟨hn,ht⟩ := h.inner i hi
  have hh : f (turn d (X i)) = mate k (color d (X i)) (f (X i)) := not_not.mp hn
  rw [← ht, hh, hc]
  rfl

theorem Run.map (h : Run f d X l) (hv : Valid k mix f)
    (hc : color d (X 0) = color e (f (X 0))) :
    Run f e (f ∘ X) l := by
  have hcolor (i : ℕ) (hi : i < l) : color d (X i) = color e (f (X i)) := by
    induction i with
    | zero => exact hc
    | succ i ih =>
      have hc' := ih (by omega)
      rw [← follows h hi hc', ← (h.inner i hi).2, color_flip, color_flip, hc']
  have hl := h.pos
  exact ⟨hl, (broken_map hv (color_opposite hc)).mpr h.first,
    (broken_map hv (hcolor (l-1) (by omega))).mpr h.last,
    fun i hi => ⟨fun hb => (h.inner i hi).1 ((broken_map hv (hcolor i (by omega))).mp hb),
      follows h hi (hcolor i (by omega))⟩⟩

theorem Run.partner (h : Run f false X l) (hv : Valid k mix f) :
    ∃ (rev : Bool) (Y : ℕ → Pts k), Run f false Y l ∧
      ∀ i < l, f (X i) = Y (if rev then l-1-i else i) := by
  by_cases hc : (X 0).2.2 = (f (X 0)).2.2
  · exact ⟨false,_, h.map hv (e := false) hc, fun _ _ => rfl⟩
  have he : color false (X 0) = color true (f (X 0)) := by
    change (X 0).2.2 = !(f (X 0)).2.2
    cases h1 : (X 0).2.2 <;> cases h2 : (f (X 0)).2.2 <;> simp_all
  refine ⟨true,_, (h.map hv he).reverse, ?_⟩
  intro i hi
  change f (X i) = f (X (l-1-(l-1-i)))
  rw [show l-1-(l-1-i)=i by omega]

private theorem agree (h : Run f d X l) (g : Run f d Y m) (he : X 0 = Y 0)
    (i : ℕ) (hi : i < l) (hi' : i < m) : X i = Y i := by
  induction i with
  | zero => exact he
  | succ i ih =>
    rw [← (h.inner i hi).2, ← (g.inner i hi').2, ih (by omega) (by omega)]

private theorem len_le (h : Run f d X l) (g : Run f d Y m) (he : X 0 = Y 0) :
    m ≤ l := by
  have hl := h.pos
  by_contra! hm
  have ht := h.last
  rw [agree h g he _ (by omega) (by omega)] at ht
  exact (g.inner (l-1) (by omega)).1 ht

theorem Run.unique (h : Run f d X l) (g : Run f d Y m) (he : X 0 = Y 0) :
    l = m ∧ ∀ i < l, X i = Y i := by
  have hm := le_antisymm (len_le g h he.symm) (len_le h g he)
  exact ⟨hm, fun i hi => agree h g he i hi (hm ▸ hi)⟩

end GraphClustering.Cycle.Diag.Cut
end
