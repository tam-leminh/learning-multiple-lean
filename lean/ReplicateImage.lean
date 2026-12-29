module

public import ReplicatePi

/-! Products with finite observable contexts and conditional, independent latent draws. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Probe GraphClustering.Angular
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Replicate

variable {m n p : ℕ}
variable {G X Z W : Type} [MeasurableSpace G] [Fintype G] [MeasurableSingletonClass G]
variable [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace W]
variable {q : Measure G} [IsProbabilityMeasure q]
variable {μ : G → Measure X} {ν : G → Measure Z}
variable [∀ g, IsProbabilityMeasure (μ g)] [∀ g, IsProbabilityMeasure (ν g)]
variable {a : G → X × Z → ℝ≥0∞} {t : G → X × Z → W}

abbrev draws (μ : G → Measure X) (g : Fin m → G) :=
  Measure.pi (fun i => μ (g i))

omit [Fintype G] [MeasurableSingletonClass G] [MeasurableSpace G] in
theorem mpair {V : Type} [MeasurableSpace V] (g : Fin m → G)
    {f : G → X × Z → V} (hf : ∀ o, Measurable (f o)) :
    Measurable (fun u : (Fin m → X) × (Fin m → Z) => fun i => f (g i) (u.1 i,u.2 i)) :=
  Measurable.of_eval fun i => (hf (g i)).comp
    (((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd))

omit [Fintype G] [MeasurableSingletonClass G] [MeasurableSpace G] in
theorem mprod {f : Fin m → X × Z → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    Measurable (fun u : (Fin m → X) × (Fin m → Z) => ∏ i, f i (u.1 i,u.2 i)) :=
  measurable_fun_prod _ fun i _ => (hf i).comp
    (((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd))

def imageLaw (q : Measure G) (μ : G → Measure X) (ν : G → Measure Z)
    (a : G → X × Z → ℝ≥0∞) (t : G → X × Z → W) (m : ℕ) : Measure (Fin m → W) :=
  ∑ g : Fin m → G, (iid m q {g}) •
    (((draws μ g).prod (draws ν g)).withDensity (fun u => ∏ i, a (g i) (u.1 i,u.2 i))).map
      (fun u i => t (g i) (u.1 i,u.2 i))

omit [IsProbabilityMeasure q] [∀ g, IsProbabilityMeasure (μ g)] in
theorem image_int (ha : ∀ o, Measurable (a o)) (ht : ∀ o, Measurable (t o))
    {F : (Fin m → W) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ y, F y ∂imageLaw q μ ν a t m) =
      ∫⁻ g, ∫⁻ x, ∫⁻ z, (∏ i, a (g i) (x i,z i)) * F (fun i => t (g i) (x i,z i))
        ∂draws ν g ∂draws μ g ∂iid m q := by
  rw [imageLaw,lintegral_finsetSum_measure,lintegral_fintype (μ := iid m q)]
  refine sum_congr rfl fun g _ => ?_
  have hd := mprod (fun i => ha (g i))
  have hm := mpair g ht
  rw [lintegral_smul_measure,smul_eq_mul,lintegral_map hF hm,mul_comm]
  congr 1
  exact (lintegral_withDensity_eq_lintegral_mul _ hd (hF.comp hm)).trans
    (lintegral_prod _ (hd.mul (hF.comp hm)).aemeasurable)

theorem three_prod {f : Fin m → G → X × Z → ℝ≥0∞} (hf : ∀ i o, Measurable (f i o)) :
    (∫⁻ g, ∫⁻ x, ∫⁻ z, ∏ i, f i (g i) (x i,z i) ∂draws ν g ∂draws μ g ∂iid m q) =
      ∏ i, ∫⁻ o, ∫⁻ x, ∫⁻ z, f i o (x,z) ∂ν o ∂μ o ∂q := by
  refine Eq.trans ?_ (pi_int (fun _ => q) (f := fun i o =>
    ∫⁻ x, ∫⁻ z, f i o (x,z) ∂ν o ∂μ o) (fun _ => measurable_of_countable _))
  apply lintegral_congr
  intro g
  refine Eq.trans ?_ (pi_int (fun i => μ (g i)) (f := fun i x =>
    ∫⁻ z, f i (g i) (x,z) ∂ν (g i)) (fun i => (hf i (g i)).lintegral_prod_right'))
  apply lintegral_congr
  intro x
  exact pi_int (fun i => ν (g i)) (f := fun i z => f i (g i) (x i,z))
    (fun i => (hf i (g i)).comp (measurable_const.prodMk measurable_id))

def Image (q : Measure G) (μ : G → Measure X) (ν : G → Measure Z)
    (a : G → X × Z → ℝ≥0∞) (t : G → X × Z → W) (ρ : Measure W) : Prop :=
  ∀ s, MeasurableSet s →
    (∫⁻ o, ∫⁻ x, ∫⁻ z, a o (x,z) * s.indicator 1 (t o (x,z)) ∂ν o ∂μ o ∂q) = ρ s

theorem image_iid (ha : ∀ o, Measurable (a o)) (ht : ∀ o, Measurable (t o))
    {ρ : Measure W} [SigmaFinite ρ] (h : Image q μ ν a t ρ) (m : ℕ) :
    imageLaw q μ ν a t m = iid m ρ := by
  symm
  apply Measure.pi_eq
  intro s hs
  have hm := MeasurableSet.univ_pi hs
  rw [← lintegral_indicator_one hm,image_int ha ht (measurable_one.indicator hm)]
  let f (i : Fin m) (o : G) (u : X × Z) := a o u * (s i).indicator 1 (t o u)
  have hf (i : Fin m) (o : G) : Measurable (f i o) :=
    (ha o).mul ((measurable_one.indicator (hs i)).comp (ht o))
  refine Eq.trans ?_ ((three_prod (q := q) (μ := μ) (ν := ν) hf).trans
    (prod_congr rfl fun i _ => h _ (hs i)))
  apply lintegral_congr
  intro g
  apply lintegral_congr
  intro x
  apply lintegral_congr
  intro z
  rw [rect_indicator,← prod_mul_distrib]

theorem tensor (ha : ∀ o, Measurable (a o)) (ht : ∀ o, Measurable (t o))
    {ρ : Measure W} [SigmaFinite ρ] (h : Image q μ ν a t ρ)
    {F : (Fin m → W) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ g, ∫⁻ x, ∫⁻ z, (∏ i, a (g i) (x i,z i)) * F (fun i => t (g i) (x i,z i))
      ∂draws ν g ∂draws μ g ∂iid m q) =
    ∫⁻ y, F y ∂iid m ρ := by
  rw [← image_iid ha ht h,image_int ha ht hF]


end GraphClustering.Replicate
end
