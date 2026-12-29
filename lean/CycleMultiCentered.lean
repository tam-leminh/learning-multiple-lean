module

public import CycleMultiShift
public import CycleFixedVarianceExact

/-! Centering deletes the choice of no noise slots. Subtracting the
noise-only cycle also deletes the choice in which every slot is noise. -/

@[expose] public section
open Finset MeasureTheory
namespace GraphClustering.Cycle.Multi
noncomputable section

def active (k : ℕ) (mixed : Bool) : Finset (Finset (Slot k)) :=
  if mixed then (univ.powerset.erase ∅).erase univ else univ.powerset.erase ∅

theorem active_nonempty {k : ℕ} {mixed : Bool} {t : Finset (Slot k)}
    (ht : t ∈ active k mixed) : t.Nonempty := by
  cases mixed <;> simp [active] at ht
  · exact ht
  · exact ht.2

theorem active_proper {k : ℕ} {t : Finset (Slot k)} (ht : t ∈ active k true) :
    ∃ a, a ∉ t := by
  by_contra! h
  exact (mem_erase.mp ht).1 (eq_univ_of_forall h)

variable {β : Type*} [Fintype β] [DecidableEq β]
  {k : ℕ} [NeZero k]

theorem W_centered (w : Slot k → β) (z m : β → ℝ) (mixed : Bool) :
    W w univ (z+m) - (∏ i, m (w i)) - (if mixed then W w univ z else 0) =
      ∑ t ∈ active k mixed, (∏ a ∈ univ \ t, m (w a)) * W w t z := by
  let F (t : Finset (Slot k)) := (∏ a ∈ univ \ t, m (w a)) * W w t z
  have he : F ∅ = ∏ i, m (w i) := by simp [F, W, degree, He]
  have hu : F univ = W w univ z := by simp [F]
  have hm : (univ : Finset (Slot k)) ∈ univ.powerset.erase ∅ := by simp
  rw [W_shift]
  change (∑ t ∈ univ.powerset, F t) - _ - _ = ∑ t ∈ active k mixed, F t
  rw [← sum_erase_add _ F (show ∅ ∈ univ.powerset by simp), he, add_sub_cancel_right]
  cases mixed
  · simp [active]
  · rw [← sum_erase_add _ F hm, hu]
    simp [active]

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem cycle_slots (k : ℕ) [NeZero k] (H : Matrix ι ι ℝ) (Y : Matrix ι κ ℝ) :
    cycle k H Y = (∑ w : Slot k → ι × κ, slotWeight H w *
      W w univ (fun b => Y b.1 b.2)) / cycleScale ι κ ^ k := by
  rw [cycle, wick, sum_coeff_monomials _ _ _ (tracePolynomial_monomials κ H k)
    (fun d => ∏ b, He (d b) (Y b.1 b.2))]
  simp only [slotDegree_apply, Fintype.card_subtype, W, degree]

abbrev Choice (β : Type*) (k : ℕ) (mixed : Bool) :=
  (Slot k → β) × ↥(active k mixed)

def coeff {mixed : Bool} (H : Matrix ι ι ℝ) (Y : Matrix ι κ ℝ)
    (a : Choice (ι × κ) k mixed) : ℝ :=
  slotWeight H a.1 * (∏ i ∈ univ \ a.2.val, Y (a.1 i).1 (a.1 i).2) / cycleScale ι κ ^ k

def centeredCycle (k : ℕ) (H : Matrix ι ι ℝ) (Y : Matrix ι κ ℝ)
    (mixed : Bool) (z : ι × κ → ℝ) : ℝ :=
  cycle k H (noiseMatrix z + Y) - fixedMean H Y k -
    (if mixed then cycle k H (noiseMatrix z) else 0)

theorem centeredCycle_sum (k : ℕ) [NeZero k] (H : Matrix ι ι ℝ) (Y : Matrix ι κ ℝ)
    (mixed : Bool) (z : ι × κ → ℝ) :
    centeredCycle k H Y mixed z =
      ∑ a : Choice (ι × κ) k mixed, coeff H Y a * W a.1 a.2.val z := by
  have h0 : (if mixed then cycle k H (noiseMatrix z) else 0) =
      (∑ w : Slot k → ι × κ, slotWeight H w *
        (if mixed then W w univ z else 0)) / cycleScale ι κ ^ k := by
    cases mixed
    · simp
    · exact cycle_slots k H (noiseMatrix z)
  rw [centeredCycle, h0, cycle_slots, fixedMean_slots, ← sub_div, ← sub_div,
    ← sum_sub_distrib, ← sum_sub_distrib, sum_div, Fintype.sum_prod_type]
  refine sum_congr rfl fun w _ => ?_
  let m (b : ι × κ) := Y b.1 b.2
  rw [← mul_sub, ← mul_sub]
  change slotWeight H w * (W w univ (z+m) - (∏ i, m (w i)) -
    (if mixed then W w univ z else 0)) / _ = _
  rw [W_centered, mul_sum, sum_div, ← sum_attach]
  refine sum_congr rfl fun t _ => ?_
  unfold coeff m
  ring

end
end GraphClustering.Cycle.Multi
