module

public import CycleDiagGammaSlots

/-! Double count the four labelled slots, first by their common entries,
then by the involution in which they form the two distinguished pairs.
The resulting weight depends on the involution and orders alone. -/

@[expose] public section
noncomputable section
namespace GraphClustering.Cycle.Diag.Marked
open Finset Gamma
open scoped Classical

variable {M : ℕ} {k : Fin 4 → Order M} {β : Type*} [Fintype β]

private theorem sum_pins (w : Pts k → β) (x : Pick k) :
    (∑ l, ∑ m, if Aligned w x l m then (shortened w x).card else 0) =
      ∑ f, if Survives w f ∧ Joins f x then 1 else 0 := by
  by_cases hw : Compatible w x
  · rw [sum_eq_single (w (pt x 0))]
    · rw [sum_eq_single (w (pt x 2))]
      · have h := (aligned_iff w x _ _).mpr ⟨hw,rfl,rfl⟩
        rw [ite_eq_left h, shortened_card hw]
        simp
      · intro m _ hm
        exact ite_eq_right fun h => hm ((aligned_iff w x _ _).mp h).2.2.symm
      · simp
    · intro l _ hl
      exact sum_eq_zero fun m _ => ite_eq_right fun h =>
        hl ((aligned_iff w x _ _).mp h).2.1.symm
    · simp
  · have hm (l m : β) : ¬Aligned w x l m := fun h => hw ((aligned_iff _ _ _ _).mp h).1
    have hn (f : Pts k → Pts k) : ¬(Survives w f ∧ Joins f x) :=
      fun h => hw (fits_compatible h.1.2.1 h.2)
    simp [hm, hn]

variable [DecidableEq β]

theorem markedCount_eq (w : Pts k → β) (a b : Pair β) (hw : occ w = table a b) :
    markedCount a b = ∑ f, if Survives w f then choices f else 0 := by
  unfold markedCount
  simp only [count_pins w a b hw]
  conv_lhs =>
    arg 2
    ext
    rw [sum_comm]
  rw [sum_comm]
  simp only [sum_pins]
  rw [sum_comm]
  refine sum_congr rfl fun f _ => ?_
  by_cases h : Survives w f
  · simp [h, choices]
  · simp [h]

theorem occ_total (w : Pts k → β) (i : Fin 4) :
    ∑ l, occ w i l = 2 * (k i).val := by
  simpa [occ, Fintype.card_subtype, Slot, Nat.mul_comm] using
    Fintype.sum_fiberwise' (fun y => w ⟨i,y⟩) (fun _ => (1 : ℕ))

omit [Fintype β] [DecidableEq β] in
private theorem weight_eq (w : Pts k → β) (f : Pts k → Pts k) :
    ((if Survives w f then choices f else 0 : ℕ) : ℝ) /
      ((2 * (k 0).val) * (2 * (k 2).val) : ℕ) =
    if Valid k false f ∧ Residual k f ∧ Fits w f then gammaWeight k f else 0 := by
  by_cases h : Full f ∧ ¬Shared block f
  · rcases h with ⟨hf,hc⟩
    by_cases hw : Fits w f
    · by_cases hu : ∃ x, Joins f x
      · obtain ⟨x,hx⟩ := hu
        simp [Survives, hf, hw, hc, hf.valid, residual hf.1 hc hx, gammaWeight]
      · have hz : choices f = 0 := by
          exact card_eq_zero.mpr (eq_empty_of_forall_notMem fun x hx =>
            hu ⟨x, (mem_filter.mp hx).2⟩)
        simp [gammaWeight, hz]
    · simp [Survives, hw]
  · have hn : ¬Survives w f := fun t => h ⟨t.1,t.2.2⟩
    simp [gammaWeight, h, hn]

theorem marks_eq (w : Pts k → β) (a b : Pair β) (hw : occ w = table a b) :
    marks a b = ∑ f, if Valid k false f ∧ Residual k f ∧ Fits w f then gammaWeight k f else 0 := by
  have ha : (∑ l, a.1.counts l) = 2 * (k 0).val := by
    have h := occ_total w 0
    rw [hw] at h
    exact h
  have hb : (∑ l, b.1.counts l) = 2 * (k 2).val := by
    have h := occ_total w 2
    rw [hw] at h
    exact h
  rw [marks, markedCount_eq w a b hw, ha, hb, Nat.cast_sum, sum_div]
  exact sum_congr rfl fun f _ => weight_eq w f

end GraphClustering.Cycle.Diag.Marked
end
