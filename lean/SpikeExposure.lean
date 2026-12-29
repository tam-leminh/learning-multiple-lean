module

public import SpikeCore
public import ProbeMeasurable

/-! Uniform section bounds after exposing a fresh Gaussian row or column. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real InnerProductSpace ContinuousLinearMap
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
open GraphClustering.Probe
namespace GraphClustering.Spike

variable {n p : ℕ}


section Measure

variable {α β ι : Type} [MeasurableSpace α] [MeasurableSpace β]
variable {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem prob_union {A B U : Set α} {a b : ℝ} (h : U ⊆ A ∪ B)
    (hA : μ.real A ≤ a) (hB : μ.real B ≤ b) : μ.real U ≤ a+b :=
  (measureReal_mono h).trans ((measureReal_union_le A B).trans (add_le_add hA hB))

theorem prob_finite [Fintype ι] {A : ι → Set α} {U : Set α} {a : ℝ}
    (h : ∀ x ∈ U, ∃ i, x ∈ A i) (hA : ∀ i, μ.real (A i) ≤ a) :
    μ.real U ≤ Fintype.card ι * a := by
  have hs : U ⊆ ⋃ i, A i := fun x hx => Set.mem_iUnion.mpr (h x hx)
  refine (measureReal_mono hs).trans ((measureReal_iUnion_fintype_le A).trans ?_)
  simpa only [sum_const,card_univ,nsmul_eq_mul] using sum_le_sum (s := univ) (fun i _ => hA i)

/-- A uniform conditional bound outside an exceptional set. Outer probability
on this set is sufficient, even without assuming its measurability. -/
theorem prob_sections {A : Set (α × β)} (hA : MeasurableSet A)
    {S : Set α} {b u : ℝ} (hS : μ.real S ≤ b) (hu : 0 ≤ u)
    (h : ∀ x ∉ S, ν.real {y | (x,y) ∈ A} ≤ u) :
    (μ.prod ν).real A ≤ b + u := by
  have hb : 0 ≤ b := measureReal_nonneg.trans hS
  apply ENNReal.toReal_le_of_le_ofReal (add_nonneg hb hu)
  rw [Measure.prod_apply hA,ENNReal.ofReal_add hb hu]
  let B := toMeasurable μ S
  have hm : MeasurableSet B := measurableSet_toMeasurable ..
  calc
    _ ≤ ∫⁻ x, B.indicator (1 : α → ℝ≥0∞) x + ENNReal.ofReal u ∂μ := by
      refine lintegral_mono fun x => ?_
      by_cases hx : x ∈ B
      · rw [Set.indicator_of_mem hx,Pi.one_apply]
        exact (prob_le_one).trans (le_add_of_nonneg_right bot_le)
      · rw [Set.indicator_of_notMem hx,zero_add]
        exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hu).mpr
          (h x (fun hx' => hx (subset_toMeasurable _ _ hx')))
    _ ≤ _ := by
      rw [lintegral_add_left (measurable_one.indicator hm),lintegral_indicator_one hm,
        lintegral_const,measure_univ,mul_one]
      refine add_le_add ?_ le_rfl
      rw [show μ B = μ S from measure_toMeasurable ..]
      exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hb).mpr hS

end Measure

abbrev iid (n p : ℕ) := noise (Fin n) (Fin p)

theorem expose_column {q : E p} (hq : ‖q‖ = 1) {A : Set (Rect n p × E n)}
    (hA : MeasurableSet A) (hi : ∀ G x, (G,x) ∈ A ↔ (G - rankOne ℝ (G q) q,x) ∈ A) :
    (iid n p).real {G | (G,G q) ∈ A} = ((iid n p).prod (stdGaussian (E n))).real A := by
  have hm : Measurable (A.indicator (1 : Rect n p × E n → ℝ≥0∞)) :=
    measurable_one.indicator hA
  have hz : Measurable (fun G : Rect n p => (G,G q)) :=
    (continuous_id.prodMk (continuous_id.clm_apply continuous_const)).measurable
  have hZ : MeasurableSet {G | (G,G q) ∈ A} := hA.preimage hz
  rw [measureReal_def,measureReal_def,← lintegral_indicator_one hZ,
    ← lintegral_indicator_one hA,lintegral_prod_symm _ hm.aemeasurable]
  congr 1
  have he := fresh_col (I := Fin n) q hq (fun x G => A.indicator 1 (G,x))
    (hm.comp measurable_swap) (by
      intro x G
      simp only [Set.indicator_apply,Pi.one_apply]
      rw [hi G x])
  simpa only [iid,Set.indicator_apply,Set.mem_ofPred_eq,Pi.one_apply] using he

theorem expose_row {b : E n} (hb : ‖b‖ = 1) {A : Set (Rect n p × E p)}
    (hA : MeasurableSet A) (hi : ∀ G x, (G,x) ∈ A ↔ (omitRow G b,x) ∈ A)
    {u : ℝ} (hu : 0 ≤ u) (h : ∀ G, (stdGaussian (E p)).real {x | (G,x) ∈ A} ≤ u) :
    (iid n p).real {G | (G,adjoint G b) ∈ A} ≤ u := by
  let B := (fun v : Rect p n × E p => (adjoint v.1,v.2)) ⁻¹' A
  have hB : MeasurableSet B :=
    hA.preimage ((adjoint.continuous.measurable.comp measurable_fst).prodMk measurable_snd)
  have hinv (G : Rect p n) (x : E p) :
      (G,x) ∈ B ↔ (G - rankOne ℝ (G b) b,x) ∈ B := by
    change (adjoint G,x) ∈ A ↔ (adjoint (G - rankOne ℝ (G b) b),x) ∈ A
    rw [map_sub,adjoint_rankOne,hi (adjoint G) x,omitRow,adjoint_adjoint]
  have hz : Measurable (fun G : Rect n p => (G,adjoint G b)) :=
    (continuous_id.prodMk (adjoint.continuous.clm_apply continuous_const)).measurable
  have hZ : MeasurableSet {G | (G,adjoint G b) ∈ A} := hA.preimage hz
  have he : (iid n p).real {G | (G,adjoint G b) ∈ A} = (iid p n).real {G | (G,G b) ∈ B} := by
    rw [measureReal_def,measureReal_def,show iid n p = (iid p n).map adjoint from noise_transpose.symm,
      Measure.map_apply adjoint.continuous.measurable hZ]
    congr 2
    ext G
    simp only [Set.mem_preimage,adjoint_adjoint,B,Set.mem_ofPred_eq]
  rw [he,expose_column hb hB hinv]
  simpa only [zero_add] using prob_sections (μ := iid p n) (ν := stdGaussian (E p))
    hB (S := ∅) (b := 0) measureReal_empty.le hu (fun G _ => h (adjoint G))

end GraphClustering.Spike
end
