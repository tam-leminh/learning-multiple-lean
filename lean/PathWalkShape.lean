module

public import PathWalkBase

/-! Two placements represent the same pattern if a common permutation
of vertex labels identifies all path positions and fixes the prescribed root. -/

@[expose] public section
noncomputable section
namespace GraphClustering.Path.Walk
open Degree Finset
open scoped Classical

variable {K n L : ℕ} {p q r : Fin K → Seg n L} {o : Option (Fin n)}

def Same (p q : Fin K → Seg n L) (o : Option (Fin n)) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), (∀ v ∈ o.toFinset, σ v = v) ∧
    ∀ j, List.ofFn (fun i => σ ((p j).2 i)) = List.ofFn (q j).2

theorem same_refl (p : Fin K → Seg n L) (o : Option (Fin n)) : Same p p o :=
  ⟨Equiv.refl _, fun _ _ => rfl, fun _ => rfl⟩

theorem Same.symm (h : Same p q o) : Same q p o := by
  obtain ⟨σ,hσ,h⟩ := h
  refine ⟨σ.symm, fun v hv => σ.symm_apply_eq.mpr (hσ v hv).symm, fun j => ?_⟩
  simpa [List.map_ofFn, Function.comp_def] using congrArg (List.map σ.symm) (h j).symm

theorem Same.trans (h : Same p q o) (h' : Same q r o) : Same p r o := by
  obtain ⟨σ,hσ,h⟩ := h
  obtain ⟨τ,hτ,h'⟩ := h'
  refine ⟨σ.trans τ, fun v hv => by simp [hσ v hv, hτ v hv], fun j => ?_⟩
  apply Eq.trans _ (h' j)
  simpa [List.map_ofFn, Function.comp_def] using congrArg (List.map τ) (h j)

theorem Same.total_eq (h : Same p q o) : total p = total q := by
  obtain ⟨_,_,h⟩ := h
  exact sum_congr rfl fun j _ => by simpa using congrArg List.length (h j)

end GraphClustering.Path.Walk
end
