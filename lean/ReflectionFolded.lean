module

public import ReflectionNormal

/-! Scaling and restriction to the positive quadrant for two absolute Gaussian variables. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Reflection


variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {X W : ℝ≥0 → Ω → ℝ} {T s t : ℝ≥0} {n k j : ℕ} {a b : ℝ}


theorem scale (s : ℝ≥0) :
    (folded 1).map (fun x => √(s:ℝ) * x) = folded s := by
  have he : (gaussianReal 0 1).map (fun x => √(s:ℝ) * x) = gaussianReal 0 s := by
    rw [gaussianReal_map_const_mul,mul_zero,mul_one]
    congr 1
    exact NNReal.eq (sq_sqrt s.coe_nonneg)
  unfold folded
  rw [← he,Measure.map_map (by fun_prop) continuous_abs.measurable,
    Measure.map_map continuous_abs.measurable (by fun_prop)]
  simp only [Function.comp_def,abs_mul,abs_of_nonneg (sqrt_nonneg _)]

theorem folded_restrict (ht : 0 < t) :
    folded t = (2:ℝ≥0∞) • (gaussianReal 0 t).restrict (Set.Ioi 0) := by
  let μ := gaussianReal 0 t
  let _ := nullSingletonClass_gaussianReal (μ := 0) ht.ne'
  have h0 : ∀ᵐ x ∂μ, x ≠ 0 :=
    measure_eq_zero_iff_ae_notMem.mp (measure_singleton (μ := μ) (0:ℝ))
  ext A hA
  let B := A ∩ Set.Ioi (0:ℝ)
  let neg := fun x : ℝ => -x
  have hb : MeasurableSet B := hA.inter measurableSet_Ioi
  have hn : Measurable neg := measurable_neg
  have he : (abs : ℝ → ℝ) ⁻¹' A =ᵐ[μ] B ∪ neg ⁻¹' B := by
    filter_upwards [h0] with x hx
    rcases lt_or_gt_of_ne hx with hl|hr
    · simp [B,neg,abs_of_neg hl,hl.not_gt,hl]
    · simp [B,neg,abs_of_pos hr,hr.not_gt,hr]
  have hd : Disjoint B (neg ⁻¹' B) := by
    refine Set.disjoint_left.mpr fun x hx hy => ?_
    exact (Set.mem_Ioi.mp hx.2).not_ge (neg_pos.mp (Set.mem_Ioi.mp hy.2)).le
  have hm : μ.map neg = μ := by simp [μ,neg,gaussianReal_map_neg]
  rw [folded,Measure.map_apply continuous_abs.measurable hA,measure_congr he,
    measure_union hd (hb.preimage hn),← Measure.map_apply hn hb,hm,
    smul_apply,smul_eq_mul,two_mul,Measure.restrict_apply hA]

def quadrant := Set.Ioi (0:ℝ) ×ˢ Set.Ioi (0:ℝ)

def density (z : ℝ × ℝ) := gaussianPDF 0 1 z.1 * gaussianPDF 0 1 z.2

theorem folded_plane {A : Set (ℝ × ℝ)} (ha : MeasurableSet A) :
    ((folded 1).prod (folded 1)) A =
      4 * ∫⁻ z, (A ∩ quadrant).indicator density z := by
  have hQ : MeasurableSet quadrant := measurableSet_Ioi.prod measurableSet_Ioi
  unfold quadrant at hQ ⊢
  rw [folded_restrict zero_lt_one,Measure.prod_smul_left,Measure.prod_smul_right,
    Measure.prod_restrict,smul_apply,smul_apply,
    smul_eq_mul,smul_eq_mul,Measure.restrict_apply ha,gaussianReal_of_var_ne_zero 0 one_ne_zero,
    prod_withDensity (measurable_gaussianPDF _ _) (measurable_gaussianPDF _ _),
    ← Measure.volume_eq_prod,withDensity_apply _ (ha.inter hQ),
    lintegral_indicator (ha.inter hQ),← mul_assoc]
  norm_num [density]

end GraphClustering.Reflection
end
