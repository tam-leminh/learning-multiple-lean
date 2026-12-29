module

public import MatrixGeoCoordinates
public import IntervalMatrix

/-! Explicit uniform priors for the one- and two-dimensional lower bounds in Proposition 6. -/

@[expose] public section
noncomputable section
open Finset Real Filter MeasureTheory GraphClustering.Three GraphClustering.Interval
open scoped Classical ENNReal
namespace GraphClustering.MatrixGeo

def slice (a : ℝ) : Measure ℝ :=
  ENNReal.ofReal 4 • volume.restrict (Set.Icc a (a + 1/4))

instance slice_probability (a : ℝ) : IsProbabilityMeasure (slice a) where
  measure_univ := by
    rw [slice, smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
      Real.volume_Icc, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num

theorem slice_mem (a : ℝ) : ∀ᵐ t ∂slice a, t ∈ Set.Icc a (a + 1/4) := by
  have h := ae_restrict_mem (μ := (volume : Measure ℝ))
    (measurableSet_Icc (a := a) (b := a + 1/4))
  rw [ae_iff] at h ⊢
  rw [slice, smul_apply, smul_eq_mul, h, mul_zero]

theorem slice_clip {a : ℝ} (ha : -(1/2) ≤ a) (ha' : a ≤ 1/4) :
    clip =ᵐ[slice a] id := by
  filter_upwards [slice_mem a] with t ht
  exact clip_eq (abs_le.mpr ⟨ha.trans ht.1, ht.2.trans (by linarith)⟩)

theorem slice_le (a : ℝ) {K : ℝ} (h : 4 ≤ K) :
    slice a ≤ ENNReal.ofReal K • (volume : Measure ℝ) := by
  refine Measure.le_iff.mpr fun S _ => ?_
  rw [slice, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal h) (Measure.restrict_le_self S)

abbrev arcPrior := slice (-(1/2))

abbrev rectanglePrior := arcPrior.prod (slice (1/4))

theorem arc_map : arcPrior.map (matrixTarget arc) = arcPrior := by
  have h : matrixTarget arc =ᵐ[arcPrior] id := by
    filter_upwards [slice_clip (a := -(1/2)) le_rfl (by norm_num)] with t ht
    exact (arc_target t).trans ht
  rw [Measure.map_congr h, Measure.map_id]

theorem rectangle_map : rectanglePrior.map (matrixTarget rectangle) = arcPrior := by
  have h : matrixTarget rectangle =ᵐ[rectanglePrior] Prod.fst := by
    have he : ∀ᵐ x ∂rectanglePrior, clip x.1 = x.1 :=
      Measure.quasiMeasurePreserving_fst.ae
        (slice_clip (a := -(1/2)) le_rfl (by norm_num))
    filter_upwards [he] with x hx
    exact (rectangle_target x).trans hx
  rw [Measure.map_congr h, rectanglePrior, Measure.map_fst_prod, measure_univ, one_smul]

theorem arc_target_measurable : Measurable (matrixTarget arc) := by
  unfold matrixTarget
  simp_rw [arc_target]
  exact clip_continuous.measurable

theorem rectangle_target_measurable : Measurable (matrixTarget rectangle) := by
  unfold matrixTarget
  simp_rw [rectangle_target]
  exact clip_continuous.measurable.comp measurable_fst

theorem slice_strip {a : ℝ} (ha : -(1/2) ≤ a) (ha' : a ≤ 1/4) (t : ℝ)
    {w : ℝ} (hw : 0 ≤ w) :
    (slice a).real {x | |clip x - t| ≤ w} ≤ 8 * w := by
  have hs : clip ⁻¹' Set.Icc (t - w) (t + w) = {x | |clip x - t| ≤ w} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Icc, Set.mem_ofPred_eq, abs_le]
    constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith
  have hm := (Measure.map_congr (slice_clip ha ha')).trans Measure.map_id
  have h : (slice a).map clip (Set.Icc (t - w) (t + w)) ≤
      (ENNReal.ofReal 4 • (volume : Measure ℝ)) (Set.Icc (t - w) (t + w)) := by
    rw [hm]
    exact slice_le a le_rfl _
  rw [Measure.map_apply clip_continuous.measurable measurableSet_Icc, hs,
    smul_apply, smul_eq_mul, Real.volume_Icc, ← ENNReal.ofReal_mul (by norm_num),
    show (4:ℝ) * (t + w - (t - w)) = 8 * w by ring] at h
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) h

theorem strip_width {r ε : ℝ} (hr : 0 < r) (he : 0 < ε) :
    min (24 * r) ε ≤ 24 * r * min 1 (ε/r) := by
  rcases le_total 1 (ε/r) with h | h
  · rw [min_eq_left h, mul_one]
    exact min_le_left _ _
  · rw [min_eq_right h, mul_assoc, mul_div_cancel₀ _ hr.ne']
    exact (min_le_right _ _).trans (by linarith)

theorem restricted_target {a b : Law} {r ε : ℝ}
    (hb : gap a b ≤ r ∧ |b.target - a.target| ≤ ε) :
    |b.target - a.target| ≤ min (24 * r) ε := by
  refine le_min ?_ hb.2
  rw [abs_sub_comm]
  exact (target_lipschitz _ _).trans (by linarith [hb.1])

theorem arc_volume (x : ℝ) {r ε : ℝ} (hr : 0 < r) (he : 0 < ε) :
    arcPrior.real {y | gap (arc x) (arc y) ≤ r ∧ |(arc y).target - (arc x).target| ≤ ε} ≤
      192 * r ^ 1 * min 1 (ε/r) := by
  refine le_trans (measureReal_mono ?_)
    ((slice_strip (a := -(1/2)) le_rfl (by norm_num) (arc x).target
      (w := min (24 * r) ε) (by positivity)).trans ?_)
  · intro y hy
    change |clip y - (arc x).target| ≤ _
    rw [← arc_target]
    exact restricted_target hy
  · rw [pow_one]
    linarith [strip_width hr he]

theorem rectangle_volume (x : ℝ × ℝ) {r ε : ℝ} (hr : 0 < r) (he : 0 < ε) :
    rectanglePrior.real {y | gap (rectangle x) (rectangle y) ≤ r ∧
      |(rectangle y).target - (rectangle x).target| ≤ ε} ≤ 192^2 * r ^ 2 * min 1 (ε/r) := by
  let A := {t | |clip t - (rectangle x).target| ≤ min (24 * r) ε}
  let B := {u | |clip u - vertical (rectangle x)| ≤ 24 * r}
  refine le_trans (measureReal_mono (s₂ := A ×ˢ B) ?_) ?_
  · intro y hy
    constructor
    · change |clip y.1 - (rectangle x).target| ≤ _
      rw [← rectangle_target y]
      exact restricted_target hy
    · change |clip y.2 - vertical (rectangle x)| ≤ _
      rw [← rectangle_vertical y, abs_sub_comm]
      exact (vertical_lipschitz _ _).trans (by linarith [hy.1])
  rw [rectanglePrior, measureReal_prod_prod]
  have hA : arcPrior.real A ≤ 8 * min (24 * r) ε :=
    slice_strip le_rfl (by norm_num) _ (by positivity)
  have hB : (slice (1/4)).real B ≤ 8 * (24 * r) :=
    slice_strip (by norm_num) le_rfl _ (by positivity)
  refine (mul_le_mul hA hB measureReal_nonneg (by positivity)).trans ?_
  calc
    _ ≤ 8 * (24 * r * min 1 (ε/r)) * (8 * (24 * r)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (strip_width hr he) (by norm_num)) (by positivity)
    _ = _ := by ring

theorem prior_known : MatrixPrior arcPrior arc 1 192 := by
  refine ⟨by norm_num, arc_target_measurable, ?_, ?_⟩
  · rw [DensityBound, arc_map]
    exact slice_le _ (by norm_num)
  · exact Eventually.of_forall fun x _ _ hr _ he _ => arc_volume x hr he

theorem prior_unknown : MatrixPrior rectanglePrior rectangle 2 (192^2) := by
  refine ⟨by norm_num, rectangle_target_measurable, ?_, ?_⟩
  · rw [DensityBound, rectangle_map]
    exact slice_le _ (by norm_num)
  · exact Eventually.of_forall fun x _ _ hr _ he _ => rectangle_volume x hr he

end GraphClustering.MatrixGeo
end
