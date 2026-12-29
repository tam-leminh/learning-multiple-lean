module

public import PathPatternChain

/-! A directed chain through unmarked degree-two vertices has a unique
continuation. Two chains sharing an interior vertex coincide up to reversal. -/

@[expose] public section
noncomputable section
open Finset

namespace GraphClustering.Path.Pattern.Chain

variable {V : Type*} [Fintype V] [DecidableEq V] {E : Finset (V × V)} {M : Finset V}
    {f g : ℕ → V} {k l : ℕ}

/-- A segment is read only at indices from zero through k. -/
structure Word (E : Finset (V × V)) (M : Finset V) (f : ℕ → V) (k : ℕ) : Prop where
  pos : 0 < k
  start : f 0 ∈ exceptional E M
  stop : f k ∈ exceptional E M
  step : ∀ i, i < k → (f i, f (i+1)) ∈ E ∨ (f (i+1), f i) ∈ E
  interior : ∀ i, 0 < i → i < k → f i ∉ exceptional E M
  simple : ∀ i j, i ≤ k → j ≤ k → f i = f j → i = j

omit [Fintype V] in
private theorem third_neighbor {x y z v : V} (hd : degree E v = 2)
    (hx : (x,v) ∈ E ∨ (v,x) ∈ E) (hy : (y,v) ∈ E ∨ (v,y) ∈ E)
    (hz : (z,v) ∈ E ∨ (v,z) ∈ E) (hxy : x ≠ y) : z = x ∨ z = y := by
  let N := ((E.filter fun e => e.1 = v).image Prod.snd) ∪
    ((E.filter fun e => e.2 = v).image Prod.fst)
  have hn : N.card ≤ 2 := by
    rw [← hd, degree, sum_add_distrib, ← card_filter, ← card_filter]
    exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
  have hh (w : V) (h : (w,v) ∈ E ∨ (v,w) ∈ E) : w ∈ N := by
    rcases h with h | h
    · exact mem_union_right _ (mem_image.mpr ⟨(w,v), mem_filter.mpr ⟨h,rfl⟩,rfl⟩)
    · exact mem_union_left _ (mem_image.mpr ⟨(v,w), mem_filter.mpr ⟨h,rfl⟩,rfl⟩)
  have he : {x, y} = N :=
    eq_of_subset_of_card_le (insert_subset (hh _ hx) (singleton_subset_iff.mpr (hh _ hy)))
      (by simpa [hxy] using hn)
  simpa [← he] using hh _ hz

def reverse (f : ℕ → V) (k : ℕ) (i : ℕ) := f (k-i)

theorem Word.reverse (hf : Word E M f k) : Word E M (Chain.reverse f k) k := by
  refine ⟨hf.pos, by simpa [Chain.reverse] using hf.stop,
    by simpa [Chain.reverse] using hf.start, ?_, ?_, ?_⟩
  · intro i hi
    have h := hf.step (k-(i+1)) (by omega)
    rw [show k - (i+1) + 1 = k-i by omega] at h
    exact h.symm
  · intro i hi hk
    exact hf.interior (k-i) (by omega) (by omega)
  · intro i j hi hj he
    have := hf.simple (k-i) (k-j) (by omega) (by omega) he
    omega

/-- Agreement at two consecutive vertices propagates to the next break. -/
theorem Word.forward (hf : Word E M f k) (hg : Word E M g l)
    {i j : ℕ} (h : f i = g j) (h' : f (i+1) = g (j+1)) :
    ∀ d, i+d ≤ k → j+d ≤ l → f (i+d) = g (j+d) := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    match d with
    | 0 => exact fun _ _ => h
    | 1 => exact fun _ _ => h'
    | d+2 =>
      intro hi hj
      have h₀ : f (i+d) = g (j+d) := ih d (by omega) (by omega) (by omega)
      have h₁ : f (i+d+1) = g (j+d+1) := ih (d+1) (by omega) (by omega) (by omega)
      have hdeg := hf.interior (i+d+1) (by omega) (by omega)
      simp [exceptional] at hdeg
      have hh := (hg.step (j+d+1) (by omega)).symm
      rw [← h₁] at hh
      have he := third_neighbor hdeg.2 (hf.step (i+d) (by omega))
        (hf.step (i+d+1) (by omega)).symm hh
        (fun he => by have := hf.simple _ _ (by omega) (by omega) he; omega)
      rcases he with he | he
      · rw [h₀] at he
        have := hg.simple _ _ (by omega) (by omega) he
        omega
      · exact he.symm

private theorem end_le (hf : Word E M f k) (hg : Word E M g l)
    {i j : ℕ} (hi : i < k) (h : f i = g j) (h' : f (i+1) = g (j+1)) :
    l - j ≤ k - i := by
  by_contra! hlt
  have he := hf.forward hg h h' (k-i) (by omega) (by omega)
  rw [show i+(k-i) = k by omega] at he
  exact hg.interior (j+(k-i)) (by omega) (by omega) (he ▸ hf.stop)

theorem Word.of_first_edge (hf : Word E M f k) (hg : Word E M g l)
    (h : f 0 = g 0) (h' : f 1 = g 1) :
    k = l ∧ ∀ i ≤ k, f i = g i := by
  have hl := end_le hf hg hf.pos h h'
  have hk := end_le hg hf hg.pos h.symm h'.symm
  have he : k = l := by omega
  exact ⟨he, fun i hi => by simpa using hf.forward hg h h' i (by omega) (by omega)⟩

/-- One directed edge fixes the entire segment, including its index. -/
theorem Word.of_edge (hf : Word E M f k) (hg : Word E M g l)
    {i j : ℕ} (hi : i < k) (hj : j < l) (h : f i = g j) (h' : f (i+1) = g (j+1)) :
    k = l ∧ i = j ∧ ∀ a ≤ k, f a = g a := by
  let a := k-(i+1)
  let b := l-(j+1)
  have ha : a < k := by unfold a; omega
  have hb : b < l := by unfold b; omega
  have hr : Chain.reverse f k a = Chain.reverse g l b := by
    unfold Chain.reverse a b
    rwa [show k-(k-(i+1)) = i+1 by omega, show l-(l-(j+1)) = j+1 by omega]
  have hr' : Chain.reverse f k (a+1) = Chain.reverse g l (b+1) := by
    unfold Chain.reverse a b
    rwa [show k-(k-(i+1)+1) = i by omega, show l-(l-(j+1)+1) = j by omega]
  have he := end_le hf.reverse hg.reverse ha hr hr'
  have he' := end_le hg.reverse hf.reverse hb hr.symm hr'.symm
  have ij : i = j := by unfold a b at he he'; omega
  have h0 := hf.reverse.forward hg.reverse hr hr' (i+1)
    (by unfold a; omega) (by unfold b; omega)
  have h1 := hf.reverse.forward hg.reverse hr hr' i
    (by unfold a; omega) (by unfold b; omega)
  unfold Chain.reverse a b at h0 h1
  rw [show k-(k-(i+1)+(i+1)) = 0 by omega, show l-(l-(j+1)+(i+1)) = 0 by omega] at h0
  rw [show k-(k-(i+1)+i) = 1 by omega, show l-(l-(j+1)+i) = 1 by omega] at h1
  have hfull := hf.of_first_edge hg h0 h1
  exact ⟨hfull.1, ij, hfull.2⟩

/-- Any interior overlap forces the two segments to agree or to be reversals. -/
theorem Word.overlap (hf : Word E M f k) (hg : Word E M g l)
    {i j : ℕ} (_hi : 0 < i) (hi' : i < k) (hj : 0 < j) (hj' : j < l)
    (h : f i = g j) :
    k = l ∧ ((i = j ∧ ∀ a ≤ k, f a = g a) ∨
      (i = l-j ∧ ∀ a ≤ k, f a = g (l-a))) := by
  have hd := hg.interior j hj hj'
  simp [exceptional] at hd
  have hp := hg.step (j-1) (by omega)
  rw [Nat.sub_add_cancel hj] at hp
  have hn := (hf.step i hi').symm
  rw [h] at hn
  have he := third_neighbor hd.2 hp (hg.step j hj').symm hn
    (fun he => by have := hg.simple _ _ (by omega) (by omega) he; omega)
  rcases he with he | he
  · have hv : f i = Chain.reverse g l (l-j) := by
      unfold Chain.reverse
      rwa [show l-(l-j) = j by omega]
    have hw : f (i+1) = Chain.reverse g l (l-j+1) := by
      unfold Chain.reverse
      rwa [show l-(l-j+1) = j-1 by omega]
    have hr := hf.of_edge hg.reverse hi' (show l-j < l by omega) hv hw
    exact ⟨hr.1, .inr hr.2⟩
  · have hr := hf.of_edge hg hi' hj' h he
    exact ⟨hr.1, .inl hr.2⟩

end GraphClustering.Path.Pattern.Chain
end
