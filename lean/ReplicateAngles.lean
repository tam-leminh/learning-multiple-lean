module

public import ReplicateJoint

/-! Reduction of a single weighted angle law to its integral over two Gaussian directions. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Probe GraphClustering.Angular
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Replicate

variable {m n p : ℕ}
variable {G X : Type} [MeasurableSpace X]
variable {Ω : Type} [MeasurableSpace Ω]

theorem reorder (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {h : (E p × X) × (E p × X) → ℝ≥0∞} (hh : Measurable h) :
    (∫⁻ a, ∫⁻ b, h (a,b) ∂(stdGaussian (E p)).prod ν ∂(stdGaussian (E p)).prod μ) =
    ∫⁻ w, ∫⁻ b, h ((w.1,b.1),(w.2,b.2)) ∂μ.prod ν ∂pairLaw p := by
  have hm : Measurable (fun u : (E p × E p) × (X × X) =>
      h ((u.1.1,u.2.1),(u.1.2,u.2.2))) := hh.comp
    ((measurable_fst.fst.prodMk measurable_snd.fst).prodMk
      (measurable_fst.snd.prodMk measurable_snd.snd))
  rw [lintegral_prod _ hh.lintegral_prod_right'.aemeasurable,
    pairLaw,lintegral_prod _ hm.lintegral_prod_right'.aemeasurable]
  apply lintegral_congr
  intro w
  let H (z : X) (v : E p) := ∫⁻ x, h ((w,z),(v,x)) ∂ν
  have hH : Measurable (Function.uncurry H) :=
    Measurable.lintegral_prod_right' (hh.comp
      ((measurable_const.prodMk measurable_fst.fst).prodMk
        (measurable_fst.snd.prodMk measurable_snd)))
  refine Eq.trans ?_ ((lintegral_lintegral_swap (μ := μ) (ν := stdGaussian (E p))
    (f := H) hH.aemeasurable).trans ?_)
  · exact lintegral_congr fun z => lintegral_prod _
      (hh.comp ((measurable_const (a := (w,z))).prodMk measurable_id)).aemeasurable
  · exact lintegral_congr fun v => (lintegral_prod _
      (hm.comp ((measurable_const (a := (w,v))).prodMk measurable_id)).aemeasurable).symm


variable [MeasurableSpace G] [Fintype G] [MeasurableSingletonClass G]
variable {q : Measure G}
variable [IsProbabilityMeasure q] {μ ν : G → Measure X}
variable [∀ o, IsProbabilityMeasure (μ o)] [∀ o, IsProbabilityMeasure (ν o)]
variable {h : G → (E p × X) × (E p × X) → ℝ≥0∞}

def packed (μ ν : G → Measure X) (h : G → (E p × X) × (E p × X) → ℝ≥0∞)
    (o : G) (w : E p × E p) :=
  ∫⁻ b, h o ((w.1,b.1),(w.2,b.2)) ∂(μ o).prod (ν o)

omit [Fintype G] [MeasurableSingletonClass G] [MeasurableSpace G] in
theorem mpacked (hh : ∀ o, Measurable (h o)) (o : G) :
    Measurable (packed μ ν h o) :=
  Measurable.lintegral_prod_right' ((hh o).comp
    ((measurable_fst.fst.prodMk measurable_snd.fst).prodMk
      (measurable_fst.snd.prodMk measurable_snd.snd)))

omit [Fintype G] [MeasurableSingletonClass G] [MeasurableSpace G] in
theorem angle_at (hh : ∀ o, Measurable (h o)) (o : G)
    {s : Set ℝ} (hs : MeasurableSet s) :
    (∫⁻ a, ∫⁻ b, h o (a,b) * s.indicator 1 (scaled a.1 b.1)
      ∂(stdGaussian (E p)).prod (ν o) ∂(stdGaussian (E p)).prod (μ o)) =
    ∫⁻ w, packed μ ν h o w * s.indicator 1 (scaled w.1 w.2) ∂pairLaw p := by
  have hm : Measurable (fun u : (E p × X) × (E p × X) => scaled u.1.1 u.2.1) := by
    change Measurable ((Function.uncurry (scaled (p := p))) ∘
      fun u : (E p × X) × (E p × X) => (u.1.1,u.2.1))
    exact mscaled.comp (measurable_fst.fst.prodMk measurable_snd.fst)
  refine (reorder (μ o) (ν o) ((hh o).mul ((measurable_one.indicator hs).comp hm))).trans ?_
  apply lintegral_congr
  intro w
  exact lintegral_mul_const (μ := (μ o).prod (ν o)) (s.indicator 1 (scaled w.1 w.2)) (show Measurable (fun b : X × X =>
      h o ((w.1,b.1),(w.2,b.2))) from (hh o).comp
        ((measurable_const.prodMk measurable_fst).prodMk (measurable_const.prodMk measurable_snd)))

omit [IsProbabilityMeasure q] in
theorem angle_image (hh : ∀ o, Measurable (h o))
    {F : Weight p} (he : ∀ w v, (∫⁻ o, packed μ ν h o (w,v) ∂q) = F w v) :
    Image q (fun o => (stdGaussian (E p)).prod (μ o))
      (fun o => (stdGaussian (E p)).prod (ν o))
      h (fun _ u => scaled u.1.1 u.2.1) (angularLaw F) := by
  intro s hs
  have hm : Measurable (Function.uncurry (packed μ ν h)) :=
    measurable_from_prod_countable_right (mpacked hh)
  let H (o : G) (w : E p × E p) := packed μ ν h o w * s.indicator 1 (scaled w.1 w.2)
  have hH : Measurable (Function.uncurry H) :=
    hm.mul ((measurable_one.indicator hs).comp (mscaled.comp measurable_snd))
  refine Eq.trans (lintegral_congr (fun o => angle_at (μ := μ) (ν := ν) hh o hs))
    ((lintegral_lintegral_swap (μ := q) (ν := pairLaw p) (f := H) hH.aemeasurable).trans ?_)
  rw [angularLaw,Measure.map_apply mscaled hs,withDensity_apply _ (mscaled hs),
    ← lintegral_indicator (mscaled hs)]
  apply lintegral_congr
  intro w
  unfold H
  rw [lintegral_mul_const _ (measurable_of_countable _),he]
  by_cases hw : scaled w.1 w.2 ∈ s <;> simp [hw,Function.uncurry]


end GraphClustering.Replicate
end
