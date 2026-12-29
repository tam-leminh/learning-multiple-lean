module

public import UniformRateCost
public import UniformRateCoupling
public import PathRawEvent

/-! Compare the two selections using the very same bit words. Conditional
on the graph, a union over its vertices is enough for all candidates. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
namespace GraphClustering.UniformWalk.Rate
open Degree LocalLaw GraphSample MeasureTheory ProbabilityTheory Finset
open Path.Raw (Point Words wordLaw drawBits)
open scoped ENNReal Classical
variable {ℓ n j : ℕ} [NeZero ℓ] {δ R M : ℝ} {η : Param ℓ}

theorem conditional_error (hδ : 0 < δ) (hη : InBox δ R η)
    (hR : R < (n:ℝ)) (hj : 0 < j) (g : Graph n) :
    wordLaw n j {z | draw η g z ≠ drawBits η g z} ≤
      ENNReal.ofReal ((n:ℝ) * wordBound ℓ n j R) := by
  let p (v : Fin n) := row n j η (degree g v)
  let q (v : Fin n) := posterior η (degree g v)
  let V (v : Fin n) := {z : BitPosterior.Word (n^j) |
    sample (p v) (BitPosterior.point z) ≠ sample (q v) (BitPosterior.point z)}
  let E (v : Fin n) := (fun z : Words n j => z v) ⁻¹' V v
  have hsub : {z : Words n j | draw η g z ≠ drawBits η g z} ⊆ ⋃ v, E v := by
    intro z hz
    by_contra h
    apply hz
    funext v
    exact not_ne_iff.mp fun hv => h (Set.mem_iUnion.mpr ⟨v,hv⟩)
  have h (v : Fin n) : wordLaw n j (E v) ≤ ENNReal.ofReal (wordBound ℓ n j R) := by
    have hv : MeasurableSet (V v) := (Set.to_countable _).measurableSet
    refine ((measurePreserving_eval (fun _ : Fin n => BitPosterior.words (n^j)) v).measure_preimage
      hv.nullMeasurableSet).le.trans ?_
    exact word_error (n^j) (p := p v) (q := q v)
      (fun i => (row_pos hδ hη hR hj (degree g v) i).le) (row_sum hδ hη hR hj _)
      (fun i => (posterior_pos hδ hη _ i).le) (posterior_sum hδ hη _)
      (NetEval.err_nonneg n j R) (row_error hδ hη hR hj _)
  refine (measure_mono hsub).trans ((measure_iUnion_fintype_le ..).trans
    ((sum_le_sum fun v _ => h v).trans_eq ?_))
  rw [ENNReal.ofReal_mul (by positivity)]
  simp

def failure (η : Param ℓ) : Set (Point n ℓ × Words n j) :=
  {w | draw η w.1.2.1 w.2 ≠ drawBits η w.1.2.1 w.2}

theorem measurable_failure (η : Param ℓ) :
    MeasurableSet (failure (n := n) (j := j) η) := by
  let S := {a : Graph n × Words n j | draw η a.1 a.2 ≠ drawBits η a.1 a.2}
  let proj (x : Point n ℓ × Words n j) := (x.1.2.1,x.2)
  have hm : Measurable proj := measurable_fst.snd.fst.prodMk measurable_snd
  change MeasurableSet (proj ⁻¹' S)
  exact (Set.to_countable S).measurableSet.preimage hm

set_option maxHeartbeats 600000 in
theorem graph_error (hδ : 0 < δ) (hη : InBox δ R η) (hn : 0 < n) (hR : R < (n:ℝ))
    (hj : 0 < j) (hM : M+1 ≤ (j:ℝ))
    (μ : Measure (Point n ℓ)) [IsProbabilityMeasure μ] :
    (μ.prod (wordLaw n j)).real (failure η) ≤ penalty ℓ R * (n:ℝ)^(-M) := by
  rw [measureReal_def,Measure.prod_apply (measurable_failure η)]
  have hp := (penalty_pos ℓ R).le
  refine le_trans (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (b := ENNReal.ofReal (penalty ℓ R * (n:ℝ)^(-M))) ?_)
    (ENNReal.toReal_ofReal (by positivity)).le
  have hb (x : Point n ℓ) : wordLaw n j (Prod.mk x ⁻¹' failure η) ≤
      ENNReal.ofReal (penalty ℓ R * (n:ℝ)^(-M)) :=
    (conditional_error hδ hη hR hj x.2.1).trans
      (ENNReal.ofReal_le_ofReal (total_error ℓ R hn hM))
  exact (lintegral_mono (μ := μ) hb).trans_eq (by simp)

end GraphClustering.UniformWalk.Rate
end
