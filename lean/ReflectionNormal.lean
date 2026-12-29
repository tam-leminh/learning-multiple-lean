module

public import ReflectionFinite

/-! Reflection gives the half-normal law, including the probability at zero. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Reflection


variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {X W : ℝ≥0 → Ω → ℝ} {T s t : ℝ≥0} {n k j : ℕ} {a b : ℝ}


theorem symmetry (T : ℝ≥0) (b : ℝ) :
    gaussianReal 0 T (Set.Iio (-b)) = gaussianReal 0 T (Set.Ioi b) := by
  have h := gaussianReal_map_neg (μ := 0) (v := T)
  rw [neg_zero] at h
  have e := congrArg (fun μ : Measure ℝ => μ (Set.Ioi b)) h
  simp only [Measure.map_apply measurable_neg measurableSet_Ioi] at e
  convert e using 2
  ext x
  simp

theorem gaussian_fair {Z : Ω → ℝ} (ht : T ≠ 0) (h : HasLaw Z (gaussianReal 0 T) P) :
    2 * P {ω | 0 < Z ω} = 1 := by
  let _ := nullSingletonClass_gaussianReal (μ := 0) ht
  have hs := symmetry T 0
  rw [neg_zero,measure_congr Iio_ae_eq_Iic] at hs
  rw [h.measure_eq (p := fun x => 0 < x) measurableSet_Ioi,two_mul]
  change gaussianReal 0 T (Set.Ioi 0) + gaussianReal 0 T (Set.Ioi 0) = 1
  simpa only [Set.compl_Ioi,hs] using
    (prob_add_prob_compl (μ := gaussianReal 0 T) (measurableSet_Ioi (a := (0:ℝ))))

def folded (T : ℝ≥0) := (gaussianReal 0 T).map abs

instance folded_prob : IsProbabilityMeasure (folded T) :=
  (Measure.isProbabilityMeasure_map_iff continuous_abs.measurable.aemeasurable).mpr inferInstance

theorem folded_tail (T : ℝ≥0) (hb : 0 ≤ b) :
    folded T (Set.Ioi b) = 2 * gaussianReal 0 T (Set.Ioi b) := by
  have he : (abs : ℝ → ℝ) ⁻¹' Set.Ioi b = Set.Ioi b ∪ Set.Iio (-b) := by
    ext x
    simp [lt_abs,lt_neg]
  have hd : Disjoint (Set.Ioi b) (Set.Iio (-b)) :=
    Set.disjoint_left.mpr fun x hx hy =>
      (Set.mem_Ioi.mp hx).not_ge ((Set.mem_Iio.mp hy).le.trans (by linarith))
  rw [folded,Measure.map_apply continuous_abs.measurable measurableSet_Ioi,he,
    measure_union hd measurableSet_Iio,symmetry,two_mul]

theorem Segment.law [IsProbabilityMeasure P] (h : Segment X P T)
    (hT : HasLaw (X T) (gaussianReal 0 T) P) :
    HasLaw (peak X T) (folded T) P := by
  have hm := peak_meas h.pos h.cont h.meas
  let _ : IsProbabilityMeasure (P.map (peak X T)) :=
    (Measure.isProbabilityMeasure_map_iff hm).mpr inferInstance
  refine ⟨hm,Measure.ext_of_Iic _ _ fun b => ?_⟩
  by_cases hb : 0 ≤ b
  · rw [← Set.compl_Ioi,prob_compl_eq_one_sub measurableSet_Ioi,
      prob_compl_eq_one_sub measurableSet_Ioi,Measure.map_apply_of_aemeasurable hm measurableSet_Ioi,
      folded_tail T hb]
    congr 1
    exact (h.reflect hb).trans (congrArg (2 * ·)
      (hT.measure_eq (p := fun x => b < x) measurableSet_Ioi))
  rw [Measure.map_apply_of_aemeasurable hm measurableSet_Iic,folded,
    Measure.map_apply continuous_abs.measurable measurableSet_Iic]
  have hh : (abs : ℝ → ℝ) ⁻¹' Set.Iic b = ∅ :=
    Set.eq_empty_of_forall_notMem fun x hx => hb ((abs_nonneg x).trans hx)
  rw [hh,measure_empty,measure_eq_zero_iff_ae_notMem]
  filter_upwards [h.cont,h.zero] with ω hc hz
  intro he
  exact hb (hz.symm.trans_le ((point_le hc h.pos.le).trans he))

end GraphClustering.Reflection
end
