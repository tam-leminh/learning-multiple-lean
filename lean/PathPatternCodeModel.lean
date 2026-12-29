module

public import PathPatternCodeOrdered
public import PathPatternChainName

/-! Every family of simple paths admits the suppression code, up to
injective renaming of its vertices and interpretation of its marks. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset

namespace GraphClustering.Path.Pattern
variable {V ι : Type*} [Fintype V] [DecidableEq V] {K m : ℕ} {l : Fin K → ℕ}
  {H : Finset (V × V)} {P : Finset V}

theorem suppression_of_simple_paths {i : ι} (read : Expanded K m → ι)
    (p : ∀ j, Fin (l j + 1) ↪ V)
    (hm : P.card + 2*K ≤ m) (hcov : ∀ v, v ∈ P ∨ ∃ j a, p j a = v)
    (he : ∀ j, ∀ a : Fin (l j), (p j a.castSucc, p j a.succ) ∈ H ∨
      (p j a.succ, p j a.castSucc) ∈ H)
    (hread : ∀ c : V ↪ Fin (alphabet K m (∑ j, l j)), (∀ v, 0 < (c v).val) →
      ∀ name : V ↪ VertexName, (∀ v ∈ sites P p, name v = Sum.inl (c v).val) →
      ∃ marks : Marks m (alphabet K m (∑ j, l j)),
      read (fun j => List.ofFn (fun b => name (p j b)),
        fun b => ((marks b).1.val, (marks b).2.1.val, (marks b).2.2.val)) = i) :
    HasSuppression K m read i (∑ j, l j) (rank H) := by
  let M := sites P p
  obtain ⟨c,hc⟩ := vertex_labels (p := p) hcov (by omega : P.card ≤ m)
  let name : V ↪ VertexName := ⟨Chain.name H M c, Chain.name_injective H M c⟩
  have hn (v) (hv : v ∈ M) : name v = Sum.inl (c v).val :=
    Chain.name_exceptional (by simp [exceptional, hv] : v ∈ exceptional H M) c
  obtain ⟨marks,hr⟩ := hread c hc name hn
  have hM : M.card ≤ m := (sites_card P p).trans (by simpa using hm)
  have h0 (j) : p j 0 ∈ M :=
    mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_univ j)))
  have hl (j) : p j (Fin.last (l j)) ∈ M :=
    mem_union_right _ (mem_image_of_mem _ (mem_univ j))
  refine suppression_of_segments read p hM (degree_unmarked (p := p) he hcov)
    h0 hl name marks (fun j => ⟨_, hn _ (h0 j)⟩) ?_ hr
  intro j a b hab
  have hs := alphabet_space K m (∑ x, l x)
  have ht := single_le_sum (f := l) (fun _ _ => Nat.zero_le _) (mem_univ j)
  exact (Chain.segment_word (he j) hab).to_use c (by omega)

end GraphClustering.Path.Pattern
end
