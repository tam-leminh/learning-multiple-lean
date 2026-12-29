module

public import PathWalkBase
public import LocalOverlapPaths

/-! The only closed pair of embedded paths with no excess is a path
followed by its reversal. The statement includes paths of length zero. -/

@[expose] public section
noncomputable section
namespace GraphClustering.Path.Walk
open Degree Finset
open scoped Classical

variable {n L ℓ : ℕ}

def revSeg (s : Seg n L) : Seg n L :=
  ⟨s.1, ⟨s.2 ∘ Fin.rev, s.2.injective.comp Fin.rev_injective⟩⟩

@[simp] theorem start_revSeg (s : Seg n L) : start (revSeg s) = stop s := by
  change s.2 (Fin.rev 0) = s.2 (Fin.last _)
  rw [Fin.rev_zero]

@[simp] theorem stop_revSeg (s : Seg n L) : stop (revSeg s) = start s := by
  change s.2 (Fin.rev (Fin.last _)) = s.2 0
  rw [Fin.rev_last]

@[simp] theorem revSeg_revSeg (s : Seg n L) : revSeg (revSeg s) = s := by
  obtain ⟨j, f⟩ := s
  refine congrArg (Sigma.mk j) (Function.Embedding.ext fun i => ?_)
  exact congrArg f (Fin.rev_rev i)

@[simp] theorem weight_revSeg (η : Param ℓ) (x : Fin n → Label ℓ) (g : Graph n)
    (t : ℝ) (s : Seg n L) : weight η x g t (revSeg s) = weight η x g t s :=
  congrArg (t ^ s.1.val * ·) (product_reverse (centered_symm _) s.2)

@[simp] theorem coeff_revSeg (d : Fin n → ℕ) (e : Candidate) (s : Seg n L) :
    coeff d e (revSeg s) = coeff d e s := by
  simp only [coeff, start_revSeg, stop_revSeg, show (revSeg s).1 = s.1 from rfl]
  split
  · next h =>
      have he : Fin.last s.1.val = 0 := Fin.ext h
      rw [stop, he]
      rfl
  · exact mul_comm _ _

private theorem same_ends_different {s t : Seg n L}
    (h₀ : start s = start t) (h₁ : stop s = stop t) (hne : t ≠ s) :
    LocalLaw.DifferentPaths s.2 t.2 := by
  refine ⟨h₀,h₁,?_⟩
  obtain ⟨j,f⟩ := s
  obtain ⟨k,g⟩ := t
  by_cases he : j = k
  · subst k
    right
    by_contra! hx
    exact hne (congrArg (Sigma.mk j) (Function.Embedding.ext fun i => (hx i i rfl).symm))
  · exact Or.inl fun h => he (Fin.ext h)

private theorem rev_vertices (s : Seg n L) :
    LocalLaw.pathVertices (revSeg s).2 = univ.image s.2 := by
  ext x
  simp only [LocalLaw.pathVertices, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨i.rev, rfl⟩
  · rintro ⟨i,rfl⟩
    refine ⟨i.rev, ?_⟩
    change s.2 (Fin.rev (Fin.rev i)) = s.2 i
    simp

private theorem rev_step (s : Seg n L) (i : Fin s.1.val) :
    LocalLaw.pathEdge (revSeg s).2 i = step s i.rev := by
  change edge (s.2 (Fin.rev i.castSucc)) (s.2 (Fin.rev i.succ)) = _
  rw [Fin.rev_castSucc, Fin.rev_succ]
  unfold step edge
  rw [min_comm, max_comm]

private theorem rev_edges (s : Seg n L) :
    LocalLaw.edges (LocalLaw.line _) (revSeg s).2 = univ.image (step s) := by
  rw [LocalLaw.edges_line]
  ext x
  simp only [mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨i.rev, (rev_step s i).symm⟩
  · rintro ⟨i,rfl⟩
    refine ⟨i.rev, ?_⟩
    simpa using rev_step s i.rev

private theorem biUnion_two {α : Type*} [DecidableEq α] (f : Fin 2 → Finset α) :
    univ.biUnion f = f 0 ∪ f 1 := by
  ext i
  simp only [mem_biUnion,mem_univ,true_and,mem_union]
  constructor
  · rintro ⟨j,hj⟩
    fin_cases j
    · exact Or.inl hj
    · exact Or.inr hj
  · exact fun h => h.elim (fun h => ⟨0,h⟩) (fun h => ⟨1,h⟩)

theorem nonmatched_excess {p : Fin 2 → Seg n L}
    (h₀ : stop (p 0) = start (p 1)) (h₁ : stop (p 1) = start (p 0))
    (hne : p 1 ≠ revSeg (p 0)) : 0 < excess p none ∅ := by
  have h := LocalLaw.different_rank (same_ends_different
    ((start_revSeg _).trans h₀) ((stop_revSeg _).trans h₁.symm) hne)
  rw [rev_vertices,rev_edges,LocalLaw.edges_line] at h
  apply Nat.sub_pos_of_lt
  simp only [verts, edges, traversed, extra, Option.toFinset_none, biUnion_empty,
    empty_union, union_empty, biUnion_two]
  exact Nat.lt_succ_of_le h

end GraphClustering.Path.Walk
end
