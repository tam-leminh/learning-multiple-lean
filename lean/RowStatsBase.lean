module

public import LoadTensor
public import CycleMeanPair
public import PairDirection

/-! Moment estimates, including a rule for integrating an observed statistic over its conditional laws. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.Inference GraphClustering.PairTest GraphClustering.Replicate GraphClustering.Cycle GraphClustering.LoadingPath
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.RowStats

variable {ℓ n p m : ℕ} {P : Population ℓ} {F : Classes ℓ}
variable {δ R b l u v a c M K t : ℝ} {η : Param ℓ} {g : Cube.Given}
variable {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X] {μ : Measure Ω} {ν : Measure X}
variable {f : Ω → ℝ}


structure Bound (μ : Measure Ω) (f : Ω → ℝ) (u v : ℝ) : Prop where
  lp : MemLp f 2 μ
  avg : (∫ x, f x ∂μ) = u
  moment : (∫ x, f x ^ 2 ∂μ) ≤ v

theorem Bound.weaken (h : Bound μ f u v) (hv : v ≤ M) : Bound μ f u M :=
  {h with moment := h.moment.trans hv}

theorem Bound.scale (h : Bound μ f u v) (a : ℝ) :
    Bound μ (fun x => a * f x) (a * u) (a^2*v) := by
  refine ⟨h.lp.const_mul _,by rw [integral_const_mul,h.avg],?_⟩
  simp_rw [mul_pow,integral_const_mul]
  exact mul_le_mul_of_nonneg_left h.moment (sq_nonneg _)

theorem Bound.move {G : Ω → X} {Y : X → ℝ} (h : Bound μ (fun x => Y (G x)) u v)
    (hp : MeasurePreserving G μ ν) (hy : Measurable Y) :
    Bound ν Y u v := by
  refine ⟨?_,?_,?_⟩
  · rw [← hp.map_eq,memLp_map_measure_iff hy.aestronglyMeasurable hp.measurable.aemeasurable]
    exact h.lp
  · rw [← hp.map_eq,integral_map hp.measurable.aemeasurable hy.aestronglyMeasurable]
    exact h.avg
  · rw [← hp.map_eq,integral_map hp.measurable.aemeasurable
      (hy.pow_const 2).aestronglyMeasurable]
    exact h.moment

theorem Bound.map {G : X → Ω} (h : Bound μ f u v) (hp : MeasurePreserving G ν μ) :
    Bound ν (fun x => f (G x)) u v := by
  refine ⟨h.lp.comp_measurePreserving hp,?_,?_⟩
  · rw [← h.avg]
    exact hp.hasLaw.integral_comp h.lp.aestronglyMeasurable
  · exact (hp.hasLaw.integral_comp h.lp.integrable_sq.aestronglyMeasurable).le.trans h.moment

theorem pool [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {Y : Ω × X → ℝ} {A B : Ω → ℝ} (hy : Measurable Y) (hb : Integrable B μ)
    (h : ∀ᵐ x ∂μ, Bound ν (fun y => Y (x,y)) (A x) (B x)) :
    Bound (μ.prod ν) Y (∫ x, A x ∂μ) (∫ x, B x ∂μ) := by
  have hsq : Integrable (fun z => Y z ^ 2) (μ.prod ν) := by
    refine (integrable_prod_iff (hy.pow_const 2).aestronglyMeasurable).mpr ⟨?_,?_⟩
    · exact h.mono fun _ hx => hx.lp.integrable_sq
    simp only [Real.norm_of_nonneg (sq_nonneg _)]
    refine hb.mono' ((hy.pow_const 2).stronglyMeasurable.integral_prod_right'
      (ν := ν)).aestronglyMeasurable ?_
    filter_upwards [h] with x hx
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
    exact hx.moment
  have hl := (memLp_two_iff_integrable_sq hy.aestronglyMeasurable).2 hsq
  refine ⟨hl,?_,?_⟩
  · rw [integral_prod _ (hl.integrable (by norm_num))]
    exact integral_congr_ae (h.mono fun _ hx => hx.avg)
  rw [integral_prod _ hsq]
  exact integral_mono_ae hsq.integral_prod_left hb (h.mono fun _ hx => hx.moment)

theorem pool_right [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {Y : Ω × X → ℝ} {A B : X → ℝ} (hy : Measurable Y) (hb : Integrable B ν)
    (h : ∀ᵐ y ∂ν, Bound μ (fun x => Y (x,y)) (A y) (B y)) :
    Bound (μ.prod ν) Y (∫ y, A y ∂ν) (∫ y, B y ∂ν) :=
  Bound.move (Y := Y) (G := Prod.swap) (pool (hy.comp measurable_swap) hb h)
    Measure.measurePreserving_swap hy

end GraphClustering.RowStats
end
