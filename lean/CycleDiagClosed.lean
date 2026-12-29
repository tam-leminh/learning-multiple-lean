module

public import CycleDiagClosedBase
public import CycleLoop

/-! Appendix P, (56). On two traces the complete diagrams have no means.
Reindex the unbroken pairings by factor-preserving permutations and their
compatible label arrays by the entries of a single trace. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
namespace GraphClustering.Cycle.Diag
open Finset

open scoped Classical

variable {M : ℕ} {σ : Type*} {r : Order M}

private abbrev pairOrders (r : Order M) := fun _ : Bool => r

/-- Read the labels of the second trace through the permutation of the
first trace's positions, as in `pairContribution`. -/
private def paired (r : Order M) (e : CompletePair r.val) :
    Pts (pairOrders r) → Pts (pairOrders r)
  | ⟨false,x⟩ => ⟨true,e.1.symm x⟩
  | ⟨true,y⟩ => ⟨false,e.1 y⟩

private theorem paired_valid (e : CompletePair r.val) :
    Valid (pairOrders r) false (paired r e) := by
  constructor
  · rintro ⟨_|_,x⟩ <;> simp [paired]
  · rintro ⟨_|_,x⟩ _ <;> simp [paired]
  · intro i
    refine ⟨(0,false),?_⟩
    cases i <;> simp [paired]
  · simp

private theorem paired_unbroken (e : CompletePair r.val) :
    Unbroken (paired r e) false := by
  rintro ⟨x,c,h⟩
  apply h
  have hr (z) : e.1.symm (rowMate z) = rowMate (e.1.symm z) := by
    apply e.1.injective
    rw [e.2.1, e.1.apply_symm_apply, e.1.apply_symm_apply]
  have hc (z) : e.1.symm (colMate z) = colMate (e.1.symm z) := by
    apply e.1.injective
    rw [e.2.2, e.1.apply_symm_apply, e.1.apply_symm_apply]
  cases c
  · exact congrArg (fun y => (⟨true,y⟩ : Pts (pairOrders r))) (hr x)
  · exact congrArg (fun y => (⟨true,y⟩ : Pts (pairOrders r))) (hc x)

private theorem paired_shared {s : Bool → σ} (hs : s false = s true)
    (e : CompletePair r.val) : Shared s (paired r e) := by
  rintro ⟨_|_,x⟩
  · exact hs.symm
  · exact hs

private theorem paired_injective (r : Order M) : Function.Injective (paired r) := by
  intro e e' h
  apply Subtype.ext
  apply Equiv.ext
  intro x
  exact sigma_mk_injective (β := fun _ : Bool => Slot r.val) (i := false)
    (congrFun h ⟨true,x⟩)

private theorem paired_surjective {f : Pts (pairOrders r) → Pts (pairOrders r)}
    (hv : Valid (pairOrders r) false f) (hi : Unbroken f false) :
    ∃ e : CompletePair r.val, paired r e = f := by
  have ht := (bool_unbroken hv hi).2.1
  obtain ⟨j,hj,_,_,_,_,e,he,he',hr,hc⟩ := unbroken_pair hv ht
  cases j
  · refine ⟨⟨e,hr,hc⟩,?_⟩
    funext a
    rcases a with ⟨_|_,x⟩
    · exact (he' x).symm
    · exact (he x).symm
  · exact False.elim (hj rfl)

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

private def labels (r : Order M) (e : CompletePair r.val) (w : Slot r.val → ι × κ) :
    Pts (pairOrders r) → ι × κ
  | ⟨false,x⟩ => w x
  | ⟨true,y⟩ => w (e.1 y)

private theorem paired_moved (e : CompletePair r.val) (a : Pts (pairOrders r)) :
    paired r e a ≠ a := by
  rcases a with ⟨_|_,x⟩ <;> simp [paired]

private theorem raw_paired (A : Bool → Coordinate ι κ) (e : CompletePair r.val) :
    raw A (pairOrders r) (paired r e) = pairContribution κ (A false).H (A true).H e.1 := by
  rw [raw, ← sum_filter, pairContribution, sum_div]
  symm
  apply sum_bij (fun w _ => labels r e w)
  · intro w _
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rintro ⟨_|_,x⟩ <;> simp [paired, labels]
  · intro w _ u _ h
    exact funext fun x => congrFun h ⟨false,x⟩
  · intro u hu
    refine ⟨fun x => u ⟨false,x⟩,mem_univ _,?_⟩
    funext a
    rcases a with ⟨_|_,x⟩
    · rfl
    · exact (mem_filter.mp hu).2 ⟨true,x⟩
  · intro w _
    simp only [ite_eq_right (paired_moved e _), prod_const_one, mul_one, Fintype.prod_bool]
    change slotWeight (A false).H w * slotWeight (A true).H (w ∘ e.1) /
        (cycleScale ι κ ^ r.val * cycleScale ι κ ^ r.val) =
      slotWeight (A true).H (w ∘ e.1) / cycleScale ι κ ^ r.val *
        (slotWeight (A false).H w / cycleScale ι κ ^ r.val)
    rw [div_mul_div_comm, mul_comm (slotWeight (A true).H _)]

private theorem term_paired (A : Bool → Coordinate ι κ) (e : CompletePair r.val) :
    term A (pairOrders r) (paired r e) =
      ((A false).c r.val / (2*r.val)) * ((A true).c r.val / (2*r.val)) *
        pairContribution κ (A false).H (A true).H e.1 := by
  rw [term, raw_paired, Fintype.prod_bool, mul_comm ((A true).c _ / _)]

private theorem paired_sum (A : Bool → Coordinate ι κ) {s : Bool → σ}
    (hs : s false = s true) (r : Order M) :
    (∑ f : Pts (pairOrders r) → Pts (pairOrders r),
      if Valid (pairOrders r) false f ∧ Shared s f ∧ Unbroken f false then
        term A (pairOrders r) f else 0) =
    ∑ e : CompletePair r.val, ((A false).c r.val / (2*r.val)) *
       ((A true).c r.val / (2*r.val)) * pairContribution κ (A false).H (A true).H e.1 := by
  rw [← sum_filter]
  symm
  apply sum_bij (fun e _ => paired r e)
  · exact fun e _ => mem_filter.mpr
      ⟨mem_univ _, paired_valid e, paired_shared hs e, paired_unbroken e⟩
  · exact fun _ _ _ _ h => paired_injective r h
  · intro f hf
    obtain ⟨hv,_,hi⟩ := (mem_filter.mp hf).2
    obtain ⟨e,he⟩ := paired_surjective hv hi
    exact ⟨e,mem_univ _,he⟩
  · exact fun e _ => (term_paired A e).symm

private theorem sum_pair_orders {F : (Bool → Order M) → ℝ}
    (hz : ∀ k, k false ≠ k true → F k = 0) :
    ∑ k, F k = ∑ r, F (pairOrders r) := by
  have h : ∑ k, F k = ∑ k with k false = k true, F k := by
    rw [sum_filter]
    refine sum_congr rfl fun k _ => ?_
    split
    · rfl
    · exact hz k ‹_›
  rw [h]
  symm
  apply sum_bij (fun r _ => pairOrders r)
  · exact fun r _ => mem_filter.mpr ⟨mem_univ _,rfl⟩
  · exact fun _ _ _ _ h => congrFun h false
  · intro k hk
    refine ⟨k false,mem_univ _,?_⟩
    funext i
    cases i
    · rfl
    · exact (mem_filter.mp hk).2
  · exact fun _ _ => rfl

variable [Nonempty ι] [Nonempty κ]

/-- The whole two-trace contribution of the unbroken matchings equals
(56) at a shared replicate and vanishes across independent replicates. -/
theorem total_unbroken [DecidableEq σ] (M : ℕ) (A : Bool → Coordinate ι κ) (s : Bool → σ) :
    total M false A s (fun k f => ¬ ∃ x c, Break k f c ⟨false,x⟩) =
      if s false = s true then Coordinate.comparison M (A false) (A true) else 0 := by
  unfold total
  split
  · rename_i hs
    rw [sum_pair_orders]
    · rw [Coordinate.comparison, comparisonCov, ← sum_coe_sort (Icc 3 M)]
      refine sum_congr rfl fun r _ => ?_
      exact (paired_sum A hs r).trans (complete_pair_weighted_sum
        (κ := κ) (A false).H (A true).symm _ _)
    · intro k hk
      refine sum_eq_zero fun f _ => ?_
      split
      · rename_i h
        exact False.elim (hk (bool_unbroken h.1 h.2.2).1)
      · rfl
  · rename_i hs
    refine sum_eq_zero fun k _ => sum_eq_zero fun f _ => ?_
    split
    · rename_i h
      exact False.elim (hs (bool_unbroken_shared h.1 h.2.2 h.2.1))
    · rfl

end GraphClustering.Cycle.Diag
end

