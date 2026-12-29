module

public import CycleMultiScore

/-! Recursion on actual labelled positions at one entry and replicate.
A partner is selected on a different trace. Both positions are removed
before continuing, so a pairing is counted once. -/

@[expose] public section
open Finset MeasureTheory
namespace GraphClustering.Cycle.Multi
noncomputable section

variable {I α : Type*} [Fintype I] [DecidableEq I] [DecidableEq α]

theorem crossCount_step (d : I → ℕ) (i : I) (hi : 0 < d i) :
    crossCount d = ∑ j ∈ univ.erase i, d j * crossCount (lower (lower d i) j) := by
  have h := integral_heProduct_step d i hi
  simp only [integral_heProduct] at h
  exact_mod_cast h

omit [Fintype I] in
theorem degree_erase (w : α → I) {s : Finset α} {a : α} (ha : a ∈ s) :
    degree w (s.erase a) = lower (degree w s) (w a) := by
  ext i
  rw [lower, Function.update_apply]
  by_cases hi : i = w a
  · subst i
    simp only [degree, filter_erase, ite_true]
    exact card_erase_of_mem (mem_filter.mpr ⟨ha, rfl⟩)
  · simp only [degree, filter_erase, hi, ite_false]
    rw [erase_eq_of_notMem (by simp [Ne.symm hi])]

private theorem drop_two {s : Finset α} {a : α} (ha : a ∈ s) (b : α) :
    ((s.erase a).erase b).card < s.card :=
  (card_le_card (erase_subset _ _)).trans_lt (card_erase_lt_of_mem ha)

def labelledCount (w : α → I) (s : Finset α) : ℕ :=
  if hs : s.Nonempty then
    ∑ j ∈ univ.erase (w hs.choose), ∑ b ∈ s.filter (fun b => w b = j),
      labelledCount w ((s.erase hs.choose).erase b)
  else 1
termination_by s.card
decreasing_by exact drop_two hs.choose_spec _

theorem labelledCount_eq (w : α → I) (s : Finset α) :
    labelledCount w s = crossCount (degree w s) := by
  rw [labelledCount]
  split_ifs with hs
  · have ha : hs.choose ∈ s := hs.choose_spec
    have hc : 0 < degree w s (w hs.choose) := card_pos.mpr
      ⟨hs.choose, mem_filter.mpr ⟨ha, rfl⟩⟩
    rw [crossCount_step _ _ hc]
    refine sum_congr rfl fun j hj => ?_
    calc
      _ = ∑ _ ∈ s.filter (fun b => w b = j),
          crossCount (lower (lower (degree w s) (w hs.choose)) j) := by
        refine sum_congr rfl fun b hb => ?_
        obtain ⟨hb, hw⟩ := mem_filter.mp hb
        have hba : b ≠ hs.choose := by
          intro he
          exact (mem_erase.mp hj).1 (hw.symm.trans (congrArg w he))
        rw [labelledCount_eq w ((s.erase hs.choose).erase b),
          degree_erase w (mem_erase.mpr ⟨hba, hb⟩), degree_erase w ha, hw]
      _ = _ := by simp [degree, sum_const]
  · rw [crossCount]
    simp [not_nonempty_iff_eq_empty.mp hs, degree]
termination_by s.card
decreasing_by exact drop_two hs.choose_spec _

variable {R β : Type*} [DecidableEq R] [DecidableEq β] {T : I → Type*}

def entrySlots (s : I → R) (w : ∀ i, T i → β) (t : ∀ i, Finset (T i))
    (r : R) (b : β) : Finset (Sigma T) :=
  univ.sigma fun i => if s i = r then (t i).filter (fun a => w i a = b) else ∅

theorem entry_count [∀ i, DecidableEq (T i)]
    (s : I → R) (w : ∀ i, T i → β) (t : ∀ i, Finset (T i)) (r : R) (b : β) :
    labelledCount Sigma.fst (entrySlots s w t r b) =
      crossCount (byEntry s (fun i => degree (w i) (t i)) r b) := by
  rw [labelledCount_eq]
  congr 1
  ext i
  rw [degree, entrySlots, filter_sigma, card_sigma, sum_eq_single i]
  · by_cases h : s i = r <;> simp [h, byEntry, degree]
  · intro j _ hj
    simp [hj]
  · simp

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [Fintype R]

/-- The multi-trace identity with actual noise slots as the recursive
pairing domain for each entry of each noise replicate. -/
theorem integral_multi_cycle_labelled (k : I → ℕ) [∀ i, NeZero (k i)]
    (s : I → R) (H : I → Matrix ι ι ℝ) (Y : I → Matrix ι κ ℝ) (mixed : I → Bool) :
    (∫ z, ∏ i, centeredCycle (k i) (H i) (Y i) (mixed i) (z (s i))
      ∂Measure.pi (fun _ : R => noise (ι × κ))) =
    ∑ a : ∀ i, Choice (ι × κ) (k i) (mixed i),
      (∏ i, coeff (H i) (Y i) (a i)) * ∏ r, ∏ b : ι × κ,
        (labelledCount Sigma.fst (entrySlots (T := fun i => Slot (k i)) s
          (fun i => (a i).1) (fun i => (a i).2.val) r b) : ℝ) := by
  rw [integral_multi_cycle]
  simp only [entry_count, contract, cycleAtom]

end
end GraphClustering.Cycle.Multi
