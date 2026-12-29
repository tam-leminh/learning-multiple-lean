module

public import PathPatternCode
public import PathPatternChain

/-! Bounds on the sizes of paths and labels for the suppression code. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset

namespace GraphClustering.Path.Pattern

variable {V : Type*} {k m K L : ℕ} {H : Finset (V × V)} {P : Finset V}
    {l : Fin K → ℕ} {p : ∀ j, Fin (l j + 1) ↪ V}

/-- Give each vertex an integer label. Zero remains free for missing
marks and absent added edges, including the all-zero-length case. -/
theorem vertex_labels [Fintype V]
    (hcov : ∀ v, v ∈ P ∨ ∃ j i, p j i = v) (hm : P.card ≤ m) :
    ∃ f : V ↪ Fin (alphabet K m (∑ j, l j)), ∀ v, 0 < (f v).val := by
  classical
  let row (i : Σ j, Fin (l j + 1)) := p i.1 i.2
  have hsub : (univ : Finset V) ⊆ P ∪ univ.image row := by
    intro v _
    apply mem_union.mpr
    exact (hcov v).imp_right fun ⟨j,i,h⟩ => mem_image.mpr ⟨⟨j,i⟩,mem_univ _,h⟩
  have hc := (card_le_card hsub).trans
    ((card_union_le _ _).trans (Nat.add_le_add hm card_image_le))
  simp only [card_univ, Fintype.card_sigma, Fintype.card_fin, sum_add_distrib, sum_const,
    smul_eq_mul, Nat.mul_one] at hc
  have hs : Fintype.card V + 1 ≤ alphabet K m (∑ j, l j) := by
    exact le_trans (by omega) (alphabet_space _ _ _)
  refine ⟨((Fintype.equivFin V).toEmbedding.trans (Fin.succEmb _)).trans
    (Fin.castLEEmb hs), ?_⟩
  intro v
  exact Nat.succ_pos _

/-- Distinct steps of a simple path use distinct edges even if the chosen
orientations are inconsistent with the direction of travel. -/
theorem simple_length_le (f : Fin (k+1) ↪ V)
    (he : ∀ i : Fin k, (f i.castSucc, f i.succ) ∈ H ∨
      (f i.succ, f i.castSucc) ∈ H) :
    k ≤ H.card := by
  have h (i : Fin k) : ∃ e : H, e.val = (f i.castSucc, f i.succ) ∨
      e.val = (f i.succ, f i.castSucc) := by
    rcases he i with hi|hi
    · exact ⟨⟨_,hi⟩, .inl rfl⟩
    · exact ⟨⟨_,hi⟩, .inr rfl⟩
  choose a ha using h
  have hinj : Function.Injective a := by
    intro i j hij
    have hval := congrArg Subtype.val hij
    rcases ha i with hi|hi <;> rcases ha j with hj|hj <;>
      rw [hi, hj, Prod.mk.injEq, f.injective.eq_iff, f.injective.eq_iff] at hval <;>
      obtain ⟨h₁,h₂⟩ := hval <;>
      have h₃ := congrArg Fin.val h₁ <;>
      have h₄ := congrArg Fin.val h₂ <;>
      apply Fin.ext <;> simp only [Fin.val_castSucc, Fin.val_succ] at h₃ h₄ <;> omega
  simpa only [Fintype.card_fin, Fintype.card_coe] using
    Fintype.card_le_of_injective a hinj

theorem traversal_bounds
    (he : ∀ j, ∀ i : Fin (l j), (p j i.castSucc, p j i.succ) ∈ H ∨
      (p j i.succ, p j i.castSucc) ∈ H)
    (hl : ∀ j, l j ≤ L) :
    (∑ j, l j) ≤ K*L ∧ (∑ j, l j) ≤ K*H.card := by
  have h (b : ℕ) (hb : ∀ j, l j ≤ b) : (∑ j, l j) ≤ K*b := by
    simpa only [card_univ, Fintype.card_fin, smul_eq_mul] using
      sum_le_card_nsmul univ l b (fun j _ => hb j)
  exact ⟨h L hl, h _ (fun j => simple_length_le (p j) (he j))⟩

variable {ι : Type*} {s : Finset ι} {C : ℝ} {T E G : ι → ℕ}

/-- Assemble independently suppressed paths. The source of the first
segment is stored separately, so length-zero paths need no chain record. -/
theorem suppression_of_chain_lists [Fintype V] [DecidableEq V]
    {M : Finset V} {i : ι} (read : Expanded K m → ι)
    (p : ∀ j, Fin (l j + 1) ↪ V)
    (hm : M.card ≤ m) (hd : ∀ v, v ∉ M → 2 ≤ degree H v)
    (name : V → VertexName)
    (marks : Marks m (alphabet K m (∑ j, l j)))
    (hlist : ∀ j, ∃ (a : Fin (alphabet K m (∑ j, l j)))
      (u : List (ChainUse (alphabet K m (∑ j, l j)))),
      u.length ≤ (Chain.segments H M (p j)).card ∧
      Sum.inl a.val :: u.flatMap chainVertices = List.ofFn (fun b => name (p j b)))
    (hread : read (fun j => List.ofFn (fun b => name (p j b)),
      fun b => ((marks b).1.val, (marks b).2.1.val, (marks b).2.2.val)) = i) :
    HasSuppression K m read i (∑ j, l j) (rank H) := by
  choose a u hu using hlist
  refine ⟨(fun j => (a j, u j), marks), ?_, ?_⟩
  · intro j
    exact (hu j).1.trans ((Chain.segments_card hd (p j)).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left 3 hm) _))
  · refine (congrArg read ?_).trans hread
    refine Prod.ext ?_ rfl
    exact funext fun j => (hu j).2

/-- All three fields of PatternCounts from a family of covered simple
paths with a fixed length cutoff and a suppression witness per pattern. -/
theorem counts_of_simple_paths (read : Expanded K m → ι)
    (hC : (K : ℝ) + m + 2 ≤ C)
    (h : ∀ i ∈ s, HasSuppression K m read i (T i) (G i))
    (hp : ∀ i ∈ s, ∃ (H : Finset (V × V)) (l : Fin K → ℕ)
      (p : ∀ j, Fin (l j + 1) ↪ V), T i = (∑ j, l j) ∧ E i = H.card ∧
      (∀ j, ∀ a : Fin (l j), (p j a.castSucc, p j a.succ) ∈ H ∨
        (p j a.succ, p j a.castSucc) ∈ H) ∧ ∀ j, l j ≤ L) :
    PatternCounts C (codeRank K m) K L s T E G := by
  have hb (i) (hi : i ∈ s) : T i ≤ K*L ∧ T i ≤ K*E i := by
    obtain ⟨H,l,p,ht,he,hstep,hl⟩ := hp i hi
    rw [ht, he]
    exact traversal_bounds (p := p) hstep hl
  exact counts_of_suppression read hC h (fun i hi => (hb i hi).1)
    (fun i hi => (hb i hi).2)

end GraphClustering.Path.Pattern
end
