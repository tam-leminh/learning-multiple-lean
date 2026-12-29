module

public import CycleScaleCritical
public import CycleScaleVerifiedMoments

/-! Appendix I at the critical number of replicates. The conditional
comparison uses the coordinate hypotheses of Lean Lemma 22 directly. -/

@[expose] public section
noncomputable section
open Real MeasureTheory Filter Topology Finset
namespace GraphClustering.Cycle.ScaleData

variable {m d : ℕ} {K B C : ℝ}

def MatchHyp (K B : ℝ) (m n p j h : ℕ) (V N : Sample m n p → ℝ) (near : Bool) : Prop :=
  ∃ (A : Fin m → ScaleData n p) (u l ε : ℝ),
    V = candidate A j ∧ N = purePrefix A h ∧
    (∀ i, (A i).Accurate u l ε) ∧ Shell j h u l ε B ∧
    (h < j → 1/8 ≤ (4:ℝ)^h*(1-u)) ∧
    (near → (4:ℝ)^j * (ε + |1-l|) ≤ 1) ∧
    Diag.Aspect (Fin n) (Fin p) K ∧
    ∀ i, Diag.Hyp (4^j) K (log n) (coordinates (4^h) A i)

/-- The comparison is uniform over the conditional matrices, the common
noise prefixes and the candidate lists. -/
theorem critical_comparison_hyp (hm : m = 2*d) (hK : 1 ≤ K)
    (hB : 0 ≤ B) (hC : 0 ≤ C) {T : ℕ → ℝ} (ht : Tendsto T atTop atTop)
    (hr : ∀ᶠ n in atTop, T n ≤ log n) {ξ : ℝ} (hξ : 0 < ξ) :
    ∀ᶠ n in atTop, ∀ {p : ℕ} [NeZero p] {I : Type} {k r : ℕ}
      (L : ℕ → ℕ → Finset I) (V : ℕ → I → Sample m n p → ℝ)
      (U N : ℕ → Sample m n p → ℝ),
      r ≤ k → k ≤ searchHorizon n → shellScale r ≤ T n → shellScale k ≤ log n →
      (∀ j ∈ Icc 1 k, ∀ h ∈ range (j+1),
        ((L j h).card : ℝ) ≤ C * exp (d * (shellScale j - shellScale h))) →
      (∀ j ∈ Icc 1 k, ∀ h ∈ range (j+1), ∀ g ∈ L j h,
        MatchHyp K B m n p j h (V j g) (N h) false) →
      (∀ j ∈ Icc 1 r, MatchHyp K B m n p j j (U j) (N j) true) →
      (law m n p).real (searchTooHigh m k (T n) L V N ∪ searchTooLow m r (T n) U N) < ξ := by
  have hb : 0 ≤ allowance m B := by unfold allowance; positivity
  filter_upwards [moments_of_hyp m hK, eventually_gt_atTop 0,
    eventually_search_comparison.{0,0} hm hC hb (comparisonConstant_nonneg m hK)
      searchError_decay ht hr hξ] with n hmom hn hcmp
  intro p _ I k r L V U N hle hk hs hs' hcard hall hone
  let _ : NeZero n := ⟨hn.ne'⟩
  let _ : IsProbabilityMeasure (noise (Fin n × Fin p)) := by unfold noise; infer_instance
  let _ : IsProbabilityMeasure (law m n p) := by unfold law; infer_instance
  apply hcmp L V U N (by unfold searchError cycleError; positivity) hs hs' hcard
  · intro j hj h hh g hg
    obtain ⟨A,u,l,ε,hv,hn',ha,hw,hsep,_,har,hyp⟩ := hall j hj h hh g hg
    refine ⟨center A j,max 1 (compVar A j h),le_max_left _ _,compVar_upper ha hw hB,
      center_upper ha hw hB hsep,?_⟩
    rw [hv,hn']
    have hx := hmom (h := h) A ((mem_Icc.mp hj).2.trans hk) har hyp
    unfold DifferenceMoments at hx
    simp_rw [centered_eq A hw.index] at hx
    exact hx
  · intro j hj
    obtain ⟨A,u,l,ε,hv,hn',ha,hw,_,hnear,har,hyp⟩ := hone j hj
    refine ⟨center A j,max 1 (compVar A j j),le_max_left _ _,?_,
      center_lower ha hw hB (hnear rfl),?_⟩
    · simpa only [sub_self,zero_add] using compVar_upper ha hw hB
    rw [hv,hn']
    have hx := hmom (h := j) A ((mem_Icc.mp hj).2.trans (hle.trans hk)) har hyp
    unfold DifferenceMoments at hx
    simp_rw [centered_eq A hw.index] at hx
    exact hx

end GraphClustering.Cycle.ScaleData
end
