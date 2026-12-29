module

public import CycleDiagRemoveBase
public import CycleDiagClosedBase

/-! Partition the unbroken diagrams according to the unique partner of
a chosen trace. The separation test is phrased in the coordinates of
the equivalence used later to factor the total. -/

@[expose] public section
open Finset
open scoped Classical
namespace GraphClustering.Cycle.Diag.Remove
noncomputable section

variable {τ : Type} [DecidableEq τ] {M : ℕ}

def separates (i : τ) (j : Partner i) (k : τ → Order M) (f : Pts k → Pts k) : Prop :=
  ∀ a, ((splitPair i j).symm (f a).1).isLeft = ((splitPair i j).symm a.1).isLeft

theorem separates_iff (i : τ) (j : Partner i) (k : τ → Order M) (f : Pts k → Pts k) :
    separates i j k f ↔
      ∀ a, ((f a).1 = i ∨ (f a).1 = j.val) ↔ (a.1 = i ∨ a.1 = j.val) := by
  refine forall_congr' fun a => ?_
  rw [Bool.eq_iff_iff, left_iff, left_iff]

theorem unique_partner (i : τ) {k : τ → Order M} {f : Pts k → Pts k}
    (hv : Valid k false f) (hi : Unbroken f i) :
    ∃! j : Partner i, separates i j k f := by
  obtain ⟨j,hji,_,_,hj,_⟩ := unbroken_pair hv hi
  refine ⟨⟨j,hji⟩, (separates_iff ..).mpr (unbroken_separate hv hi hj), ?_⟩
  intro u hu
  have h := ((separates_iff ..).mp hu ⟨i,0,false⟩).mpr (.inl rfl)
  rw [hj] at h
  exact Subtype.ext (h.resolve_left hji).symm

variable {ι κ σ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [Fintype τ]

theorem split_total (i : τ) (M : ℕ) (A : τ → Coordinate ι κ) (s : τ → σ) :
    total M false A s (fun k f => ∀ v, ¬∃ x c, Break k f c ⟨v,x⟩) =
      ∑ j : Partner i, total M false A s (fun k f =>
        separates i j k f ∧ ∀ v, ¬∃ x c, Break k f c ⟨v,x⟩) := by
  unfold total
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun f _ => ?_
  by_cases h : Valid k false f ∧ Shared s f ∧ (∀ v, ¬∃ x c, Break k f c ⟨v,x⟩)
  · obtain ⟨j,hj,huniq⟩ := unique_partner i h.1 (h.2.2 i)
    rw [sum_eq_single j]
    · rw [ite_eq_left h, ite_eq_left ⟨h.1,h.2.1,hj,h.2.2⟩]
    · intro u _ hu
      exact ite_eq_right fun h' => hu (huniq u h'.2.2.1)
    · simp
  · rw [ite_eq_right h]
    symm
    refine sum_eq_zero fun _ _ => ite_eq_right ?_
    exact fun h' => h ⟨h'.1,h'.2.1,h'.2.2.2⟩

variable {I : Type*} [Fintype I]

def labelled (τ : Type) [DecidableEq τ] [Fintype τ] (M : ℕ) (A : I → Coordinate ι κ)
    (s : I → σ) (b : I → ℝ) : ℝ :=
  ∑ labels : τ → I, (∏ u, b (labels u)) *
    total M false (A ∘ labels) (s ∘ labels) (fun k f => ∀ v, ¬∃ x c, Break k f c ⟨v,x⟩)

theorem labelled_empty [IsEmpty τ] (M : ℕ) (A : I → Coordinate ι κ)
    (s : I → σ) (b : I → ℝ) : labelled τ M A s b = 1 := by
  have ha (k : τ → Order M) (f : Pts k → Pts k) :
      Valid k false f := by
    exact ⟨fun a => isEmptyElim a.1, fun a => isEmptyElim a.1,
      fun i => isEmptyElim i, fun _ i => isEmptyElim i⟩
  have hs (l : τ → I) (k : τ → Order M) (f : Pts k → Pts k) :
      Shared (s ∘ l) f := fun a => isEmptyElim a.1
  simp [labelled, total, ha, hs, term, raw, Pts]

end
end GraphClustering.Cycle.Diag.Remove
