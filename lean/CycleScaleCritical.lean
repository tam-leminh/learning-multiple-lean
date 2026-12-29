module
public import CycleScaleGroups

/-! Appendix I at m = 2d. A common pure-noise prefix must work for all
candidates and both comparisons, including the shorter near-truth list. -/
@[expose] public section
noncomputable section
open Real MeasureTheory Filter Topology Finset
namespace GraphClustering.Cycle.ScaleData

variable {n p m j h d : ℕ} {K J B C : ℝ}

def law (m n p : ℕ) : Measure (Sample m n p) :=
  Measure.pi fun _ : Fin m => noise (Fin n × Fin p)

/-- All the analytic inputs are pointwise in the matrices, the shift
and the comparison profile. CycleScaleVerified derives the comparison from (54). -/
def Match (K J B : ℝ) (m n p j h : ℕ) (V N : Sample m n p → ℝ) (near : Bool) : Prop :=
  ∃ (A : Fin m → ScaleData n p) (u l ε : ℝ),
    V = candidate A j ∧ N = purePrefix A h ∧
    (∀ i, (A i).Accurate u l ε) ∧ Shell j h u l ε B ∧
    (h < j → 1/8 ≤ (4:ℝ)^h*(1-u)) ∧
    (near → (4:ℝ)^j * (ε + |1-l|) ≤ 1) ∧ Grouped A j h K J

/-- The simultaneous estimate is uniform in the number of features,
lists and conditional inputs. It uses no tail or moment hypothesis. -/
theorem critical_comparison (hm : m = 2*d) (hK : 0 ≤ K) (hJ : 0 ≤ J)
    (hB : 0 ≤ B) (hC : 0 ≤ C) {T : ℕ → ℝ} (ht : Tendsto T atTop atTop)
    (hr : ∀ᶠ n in atTop, T n ≤ log n) {ξ : ℝ} (hξ : 0 < ξ) :
    ∀ᶠ n in atTop, ∀ {p : ℕ} [NeZero p] {I : Type} {k r : ℕ}
      (L : ℕ → ℕ → Finset I) (V : ℕ → I → Sample m n p → ℝ)
      (U N : ℕ → Sample m n p → ℝ),
      r ≤ k → k ≤ searchHorizon n → shellScale r ≤ T n → shellScale k ≤ log n →
      (∀ j ∈ Icc 1 k, ∀ h ∈ range (j+1),
        ((L j h).card : ℝ) ≤ C * exp (d * (shellScale j - shellScale h))) →
      (∀ j ∈ Icc 1 k, ∀ h ∈ range (j+1), ∀ g ∈ L j h,
        Match K J B m n p j h (V j g) (N h) false) →
      (∀ j ∈ Icc 1 r, Match K J B m n p j j (U j) (N j) true) →
      (law m n p).real (searchTooHigh m k (T n) L V N ∪ searchTooLow m r (T n) U N) < ξ := by
  have hb : 0 ≤ allowance m B := by unfold allowance; positivity
  have hc : 0 ≤ diagramConstant K J := by unfold diagramConstant countConstant; positivity
  filter_upwards [moments_of_groups m hK hJ, eventually_gt_atTop 0,
    eventually_search_comparison.{0,0} hm hC hb hc searchError_decay ht hr hξ]
    with n hgrp hn hcmp
  intro p _ I k r L V U N hle hk hs hs' hcard hall hone
  let _ : NeZero n := ⟨hn.ne'⟩
  let _ : IsProbabilityMeasure (noise (Fin n × Fin p)) := by unfold noise; infer_instance
  let _ : IsProbabilityMeasure (law m n p) := by unfold law; infer_instance
  apply hcmp L V U N (by unfold searchError cycleError; positivity) hs hs' hcard
  · intro j hj h hh g hg
    obtain ⟨A,u,l,ε,hv,hn',ha,hw,hsep,_,hg'⟩ := hall j hj h hh g hg
    refine ⟨center A j,max 1 (compVar A j h),le_max_left _ _,compVar_upper ha hw hB,
      center_upper ha hw hB hsep,?_⟩
    rw [hv,hn']
    have hma := hgrp A ((mem_Icc.mp hj).2.trans hk) hg'
    unfold DifferenceMoments at hma
    simp_rw [centered_eq A hw.index] at hma
    exact hma
  · intro j hj
    obtain ⟨A,u,l,ε,hv,hn',ha,hw,_,hnear,hg'⟩ := hone j hj
    refine ⟨center A j,max 1 (compVar A j j),le_max_left _ _,?_,
      center_lower ha hw hB (hnear rfl),?_⟩
    · simpa only [sub_self,zero_add] using compVar_upper ha hw hB
    rw [hv,hn']
    have hma := hgrp A ((mem_Icc.mp hj).2.trans (hle.trans hk)) hg'
    unfold DifferenceMoments at hma
    simp_rw [centered_eq A hw.index] at hma
    exact hma

end GraphClustering.Cycle.ScaleData
end
