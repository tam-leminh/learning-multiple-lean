module

public import PathWalkDeltaConnected

/-! Locality of the endpoint coefficients and the exact expansion of
a deletion into masks. No conditioning on internal edges is needed. -/

@[expose] public section
noncomputable section
namespace GraphClustering.Path.Walk
open Degree Finset
open scoped Classical

variable {j n L D ℓ : ℕ} {p : Fin (j+1) → Seg n L} {g g' : Graph n}

theorem side_mem_ends (p : Fin (j+1) → Seg n L) (z : Fin (j+1) × Bool) :
    side (p z.1) z.2 ∈ ends p :=
  mem_image_of_mem _ (mem_univ z)

theorem start_mem_ends (p : Fin (j+1) → Seg n L) (k : Fin (j+1)) :
    start (p k) ∈ ends p := side_mem_ends p (k,false)

theorem stop_mem_ends (p : Fin (j+1) → Seg n L) (k : Fin (j+1)) :
    stop (p k) ∈ ends p := side_mem_ends p (k,true)

private theorem edge_mem_end {v : Fin n} (hv : v ∈ ends p) (i : Fin n) :
    (edge i v).1 ∈ ends p ∨ (edge i v).2 ∈ ends p := by
  rcases le_total i v with h|h
  · right
    simpa only [edge, max_eq_right h] using hv
  · left
    simpa only [edge, min_eq_right h] using hv

private theorem selected_congr (i : Fin n)
    (he : ∀ e : Edge n, e.1 ∈ ends p ∨ e.2 ∈ ends p → g e = g' e) :
    selected p i g = selected p i g' := by
  unfold selected
  split
  · rfl
  refine filter_congr fun z _ => ?_
  rw [he _ (edge_mem_end (side_mem_ends p z) i)]

private theorem degree_eq_of_ends
    (he : ∀ e : Edge n, e.1 ∈ ends p ∨ e.2 ∈ ends p → g e = g' e) :
    ∀ v ∈ ends p, Degree.degree g v = Degree.degree g' v := by
  intro v hv
  unfold Degree.degree
  refine sum_congr rfl fun e _ => ?_
  by_cases h : e.1 = v ∨ e.2 = v
  · have hm : e.1 ∈ ends p ∨ e.2 ∈ ends p := by
      rcases h with h|h
      · exact .inl (h.symm ▸ hv)
      · exact .inr (h.symm ▸ hv)
    rw [he e hm]
  · simp only [h, false_and, ite_false]

private theorem delete_congr (i : Fin n)
    (he : ∀ e : Edge n, e.1 ∈ ends p ∨ e.2 ∈ ends p → g e = g' e) :
    ∀ e : Edge n, e.1 ∈ ends p ∨ e.2 ∈ ends p →
      deleteVertex g i e = deleteVertex g' i e := by
  intro e h
  simp only [deleteVertex, he e h]

private theorem flag_congr (r : Basis.Word (j+1) D L)
    (hd : ∀ v ∈ ends p, Degree.degree g v = Degree.degree g' v) (k : Fin (j+1)) :
    flag (Degree.degree g) (r k) (p k) = flag (Degree.degree g') (r k) (p k) := by
  simp only [flag, hd _ (start_mem_ends p k), hd _ (stop_mem_ends p k)]

private theorem connector_congr (opened : Bool) (x : Fin n → Label ℓ) (u : Aux n ℓ)
    (hd : ∀ v ∈ ends p, Degree.degree g v = Degree.degree g' v) :
    connector opened p (signSqrt x g u) = connector opened p (signSqrt x g' u) := by
  have hs (v : Fin n) (hv : v ∈ ends p) : signSqrt x g u v = signSqrt x g' u v := by
    have hi : Basis.degIdx g v = Basis.degIdx g' v := Fin.ext (hd v hv)
    rw [signSqrt, hi, signSqrt]
  simp only [connector, hs _ (start_mem_ends p 0), hs _ (stop_mem_ends p (Fin.last _))]

variable (opened : Bool) (r : Basis.Word (j+1) D L) (p : Fin (j+1) → Seg n L)
    (i : Fin n) (a : Mask (j+1))

theorem W_local (u : Aux n ℓ) : Local p (fun x g => W opened r p x g u) := by
  intro x g g' _ _ he
  have hd := degree_eq_of_ends he
  simp only [W, connector_congr opened x u hd, flag_congr r hd]

theorem Wdeleted_local (u : Aux n ℓ) :
    Local p (fun x g => Wdeleted opened r p x g u i) := by
  intro x g g' _ _ he
  have hd := degree_eq_of_ends (delete_congr i he)
  simp only [Wdeleted, connector_congr opened x u hd, flag_congr r hd]

theorem delta_local (u : Aux n ℓ) : Local p (fun x g => delta opened r p i a x g u) := by
  intro x g g' hg hg' he
  simp only [delta, selected_congr i he, W_local opened r p u x g g' hg hg' he,
    Wdeleted_local opened r p i u x g g' hg hg' he]

theorem Wraw_local (e : Fin (j+1) → Candidate) (p : Fin (j+1) → Seg n L) (u : Aux n ℓ) :
    Local p (fun x g => Wraw opened e p x g u) := by
  intro x g g' _ _ he
  have hd := degree_eq_of_ends he
  simp only [Wraw, connector_congr opened x u hd]
  congr 1
  exact prod_congr rfl fun k _ => by
    simp only [coeff, hd _ (start_mem_ends p k), hd _ (stop_mem_ends p k)]

private theorem no_adjacent {v : Fin n} (hg : Upper g) (h : g (edge i v) ≠ true) :
    adjacent g i v = false := by
  have hf (a b : Fin n) (hab : b ≤ a) : g (a,b) = false :=
    Bool.eq_false_iff.mpr fun h' => (not_lt_of_ge hab) (hg a b h')
  rcases le_total i v with hle|hle
  · simp only [edge, min_eq_left hle, max_eq_right hle] at h
    simp [adjacent, hf v i hle, Bool.eq_false_iff.mpr h]
  · simp only [edge, min_eq_right hle, max_eq_left hle] at h
    simp [adjacent, hf i v hle, Bool.eq_false_iff.mpr h]

private theorem degree_delete_eq (hg : Upper g) (hh : ¬∃ k, hit (p k) i)
    (ha : ¬(selected p i g).Nonempty) :
    ∀ v ∈ ends p, Degree.degree g v = Degree.degree (deleteVertex g i) v := by
  intro v hv
  obtain ⟨⟨k,b⟩,_,rfl⟩ := mem_image.mp hv
  have hne : side (p k) b ≠ i := by
    intro h
    apply hh
    cases b
    · exact ⟨k,0,h⟩
    · exact ⟨k,Fin.last _,h⟩
  have hn : g (edge i (side (p k) b)) ≠ true := by
    intro h
    apply ha
    rw [selected, ite_eq_right hh]
    exact ⟨(k,b), mem_filter.mpr ⟨mem_univ _,h⟩⟩
  simpa only [no_adjacent i hg hn, Bool.false_eq_true, ite_false, add_zero] using
    deleted_degree hg hne

theorem W_eq_Wdeleted_of_absent (x : Fin n → Label ℓ) (g : Graph n) (u : Aux n ℓ)
    (hg : Upper g) (hh : ¬∃ k, hit (p k) i) (ha : ¬(selected p i g).Nonempty) :
    W opened r p x g u = Wdeleted opened r p x g u i := by
  have hd := degree_delete_eq p i hg hh ha
  have hn (k : Fin (j+1)) : ¬hit (p k) i := fun h => hh ⟨k,h⟩
  simp only [W, Wdeleted, connector_congr opened x u hd, flag_congr r hd, ite_eq_right (hn _)]

theorem delta_zero (x : Fin n → Label ℓ) (g : Graph n) (u : Aux n ℓ)
    (h : ¬Good p (some i) a) : delta opened r p i a x g u = 0 := by
  simp [delta, h]

theorem Wraw_zero (e : Fin (j+1) → Candidate) (p : Fin (j+1) → Seg n L)
    (x : Fin n → Label ℓ) (g : Graph n) (u : Aux n ℓ) (h : ¬Good p none ∅) :
    Wraw opened e p x g u = 0 := by
  have hl : ¬Linked p := fun hl => h hl.good_none
  simp [Wraw, connector, hl]

/-- Equality on every graph with no lower-triangular or diagonal bits. -/
theorem delta_sum (x : Fin n → Label ℓ) (g : Graph n) (u : Aux n ℓ) (hg : Upper g) :
    W opened r p x g u - Wdeleted opened r p x g u i =
      ∑ a, delta opened r p i a x g u * indicator g p (some i) a := by
  rw [sum_eq_single (selected p i g)]
  · rw [indicator_selected, mul_one, delta]
    by_cases h : Good p (some i) (selected p i g)
    · simp [h]
    rw [ite_eq_right (fun ha => h ha.1)]
    by_cases hl : Linked p
    · have hm : ¬((∃ k, hit (p k) i) ∨ (selected p i g).Nonempty) :=
        fun hm => h (hl.good_selected hg i hm)
      exact sub_eq_zero.mpr (W_eq_Wdeleted_of_absent opened r p i x g u hg
        (not_or.mp hm).1 (not_or.mp hm).2)
    · simp [W, Wdeleted, connector, hl]
  · intro b _ hb
    simp [delta, hb]
  · simp

end GraphClustering.Path.Walk
end
