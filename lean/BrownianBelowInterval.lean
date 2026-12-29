module

public import BrownianBelowNormal
public import Mathlib.MeasureTheory.Integral.Prod

/-! An independent Gaussian increment is unlikely to land in a narrow
interval, even when the interval location and a restriction are both
functions of the past. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
namespace GraphClustering.BrownianBelow

open Real MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal Classical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem independent_interval [IsFiniteMeasure P] {α : Type*} [MeasurableSpace α]
    {Y : Ω → α} {Z : Ω → ℝ} {T : ℝ≥0}
    (hY : AEMeasurable Y P) (hZ : HasLaw Z (gaussianReal 0 T) P) (hi : IndepFun Y Z P)
    {s : Set α} (hs : MeasurableSet s) {a : α → ℝ} (ha : Measurable a)
    {d : ℝ} (hd : 0 ≤ d) (hT : 0 < T) (hd' : 4*d ≤ √(2*π*T)) :
    P.real {ω | Y ω ∈ s ∧ Z ω ∈ Set.Icc (a (Y ω)) (a (Y ω)+d)} ≤ P.real (Y ⁻¹' s)/4 := by
  let U := {u : α × ℝ | u.1 ∈ s ∧ u.2 ∈ Set.Icc (a u.1) (a u.1+d)}
  have hU : MeasurableSet U :=
    (hs.preimage measurable_fst).inter
      ((measurableSet_le (ha.comp measurable_fst) measurable_snd).inter
        (measurableSet_le measurable_snd ((ha.comp measurable_fst).add measurable_const)))
  let c := ENNReal.ofReal (1/4)
  have hprob (y : α) : gaussianReal 0 T (Prod.mk y ⁻¹' U) ≤ s.indicator (fun _ => c) y := by
    by_cases hy : y ∈ s
    · have he : Prod.mk y ⁻¹' U = Set.Icc (a y) (a y+d) := by ext; simp [U,hy]
      rw [he, Set.indicator_of_mem hy]
      apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by norm_num : (0:ℝ) ≤ 1/4)).mpr
      exact (normal_interval hT hd).trans ((div_le_iff₀ (by positivity)).mpr (by linarith))
    · have he : Prod.mk y ⁻¹' U = ∅ := Set.eq_empty_of_forall_notMem fun _ hu => hy hu.1
      rw [he, measure_empty]
      exact bot_le
  have hm : P ((fun ω => (Y ω,Z ω)) ⁻¹' U) ≤ c * P (Y ⁻¹' s) := by
    rw [← Measure.map_apply_of_aemeasurable (hY.prodMk hZ.aemeasurable) hU,
      hi.map_prod_eq_prod_map_map hY hZ.aemeasurable, hZ.map_eq, Measure.prod_apply hU]
    exact (lintegral_mono hprob).trans_eq
      (by rw [lintegral_indicator hs,setLIntegral_const,Measure.map_apply_of_aemeasurable hY hs])
  have hr := ENNReal.toReal_mono (by unfold c; finiteness) hm
  rw [ENNReal.toReal_mul,show c.toReal = 1/4 by unfold c; norm_num] at hr
  exact hr.trans_eq (by unfold Measure.real; ring)

end GraphClustering.BrownianBelow
end
