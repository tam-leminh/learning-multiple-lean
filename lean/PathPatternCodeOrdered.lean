module

public import PathPatternCodePaths
public import PathPatternChainSplit

/-! Assemble the chain records in order over all paths of a pattern. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset

namespace GraphClustering.Path.Pattern

variable {V ι : Type*} {K m k : ℕ}

theorem name_list (p : Fin (k+1) ↪ V) (name : V → VertexName) :
    name (p 0) :: Chain.suffix p name 0 k = List.ofFn (fun i => name (p i)) := by
  rw [List.ofFn_succ]
  congr 1
  apply List.ext_getElem
  · simp [Chain.suffix]
  · intro i hi hi'
    have hi0 : i < k := by simpa [Chain.suffix] using hi
    simp only [Chain.suffix, List.getElem_map, List.getElem_range, List.getElem_ofFn,
      Nat.zero_add]
    exact congrArg name (Chain.atStep_val p (Fin.succ (⟨i,hi0⟩ : Fin k)))

variable [Fintype V] [DecidableEq V] {H : Finset (V × V)} {M : Finset V}
    {l : Fin K → ℕ}

theorem suppression_of_segments {i : ι} (read : Expanded K m → ι)
    (p : ∀ j, Fin (l j + 1) ↪ V)
    (hm : M.card ≤ m) (hd : ∀ v, v ∉ M → 2 ≤ degree H v)
    (h0 : ∀ j, p j 0 ∈ M) (hl : ∀ j, p j (Fin.last (l j)) ∈ M)
    (name : V → VertexName)
    (marks : Marks m (alphabet K m (∑ j, l j)))
    (hstart : ∀ j, ∃ a : Fin (alphabet K m (∑ j, l j)), name (p j 0) = Sum.inl a.val)
    (hw : ∀ j a b, (a,b) ∈ Chain.segments H M (p j) →
      ∃ u : ChainUse (alphabet K m (∑ j, l j)),
        chainVertices u = Chain.suffix (p j) name a.val (b.val-a.val))
    (hread : read (fun j => List.ofFn (fun b => name (p j b)),
      fun b => ((marks b).1.val, (marks b).2.1.val, (marks b).2.2.val)) = i) :
    HasSuppression K m read i (∑ j, l j) (rank H) := by
  choose a ha using hstart
  choose u hu using fun j => Chain.ordered (h0 j) (hl j) hd name (hw j)
  refine ⟨(fun j => (a j, u j), marks), ?_, ?_⟩
  · intro j
    exact (hu j).1.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 3 hm) _)
  · refine (congrArg read ?_).trans hread
    refine Prod.ext ?_ rfl
    funext j
    change Sum.inl (a j).val :: (u j).flatMap chainVertices = _
    rw [(hu j).2, ← ha j]
    exact name_list (p j) name

end GraphClustering.Path.Pattern
end
