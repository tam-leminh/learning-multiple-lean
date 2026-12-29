module

public import EarlyBound
public import GraphRule

/-! On the same conditional experiments the early event has uniformly positive limiting mass. The estimate is used in the lower bound for Theorem 4. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Replicate GraphClustering.Interval GraphClustering.Few GraphClustering.Inference GraphClustering.SearchLimit
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Early

variable {Θ G X : Type} [MeasurableSpace Θ] [MeasurableSpace G] [MeasurableSpace X]
variable {m n d j k p : ℕ} {l T b r A α V W C c₀ ε ξ a η z K : ℝ} {levels : ℕ → ℝ}
variable {P : Θ → Experiment G X n p} {E : Experiment G X n p} {q : Measure G}
variable {μ : Measure Θ} {c : Θ → ℝ} {gap : Θ → Θ → ℝ}
variable {t : Probe.Design b (probeTolerance r)} {κ : ℕ → ℝ}
variable [Fintype G] [MeasurableSingletonClass G]


def target (α a ξ : ℝ) :=
  ENNReal.ofReal (SearchLimit.chance α a - ξ) * ENNReal.ofReal (1-ξ)

theorem win_mass (h : E.Kept m t l A ξ) (hw : Weights E b) (hs : Probe.Side n p b)
    (ht : ∀ H : Fin m → Probe.Op n, (∀ i, WeightOK (H i)) →
      (∀ i, Probe.tr ((H i)^4) ≤ b*n) →
      |(standard m n p).real (ahead (lowerSplit α (clock l n)) (last l n)
        (a*sigma m (clock l n)) (score H)) - SearchLimit.chance α a| < ξ) :
    target α a ξ ≤ sampling E m (win E m l α a) := by
  have h₀ := h.initial.prob
  have hgate : MeasurableSet (initialSet E.gate m) := MeasurableSet.univ_pi fun _ => h.initial.measurable
  unfold sampling
  rw [Measure.prod_apply (win_meas E m l α a)]
  refine le_trans (mul_le_mul_right h.retained _) ?_
  rw [← setLIntegral_const,← lintegral_indicator hgate]
  refine lintegral_mono fun v => ?_
  by_cases hv : v ∈ initialSet E.gate m
  · rw [Set.indicator_of_mem hv]
    have hn := hs.hn
    have he (i : Fin m) := hw (v i) (hv i (Set.mem_univ _))
    have hb := (abs_lt.mp (ht (E.H ∘ ctx v) (fun i => (he i).1)
      (fun i => (div_le_iff₀ (by positivity : 0 < (n:ℝ))).mp (he i).2))).1
    refine (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mpr ?_
    rw [← measureReal_def]
    exact (sub_le_iff_le_add'.mpr ((neg_lt_sub_iff_lt_add.mp hb).le))
  rw [Set.indicator_of_notMem hv]
  exact bot_le

omit [Fintype G] [MeasurableSingletonClass G] in
theorem seeded_map (E : Experiment G X n p) (f : Estimator (View G m n p))
    [IsProbabilityMeasure (sampling E m)] :
    MeasurePreserving (Prod.map (Few.observe E) id) (seeded E f)
      ((sampling E m).map (Few.observe E) ⊗ₘ f.random) := by
  have hf : Measurable (Prod.map (Few.observe E (m := m)) (id : f.seed → f.seed)) :=
    mobserve.prodMap measurable_id
  refine ⟨hf,?_⟩
  ext S hS
  rw [Measure.map_apply hf hS,seeded,Measure.compProd_apply (hf hS),Measure.compProd_apply hS,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hS) mobserve]
  rfl

omit [Fintype G] [MeasurableSingletonClass G] in
theorem fail_or_success (E : Experiment G X n p) (f : Estimator (View G m n p))
    [IsProbabilityMeasure (sampling E m)] (c ε : ℝ) {B : Set (Draw G X m n p)}
    (hB : MeasurableSet B) :
    sampling E m B ≤ GraphSample.failure ((sampling E m).map (Few.observe E)) f c ε +
      success E c ε f B := by
  let S : Set (View G m n p × f.seed) := {w | ε < |f.output w-c|}
  have hS : MeasurableSet S := measurableSet_lt measurable_const
    (continuous_abs.measurable.comp (f.measurable.sub_const c))
  unfold GraphSample.failure
  rw [← (seeded_map E f).measure_preimage hS.nullMeasurableSet,← seeded_fst E f hB]
  refine le_trans (measure_mono ?_) (measure_union_le _ _)
  intro w hw
  by_cases h : ε < |f.output (Few.observe E w.1,w.2)-c|
  · exact Or.inl h
  · exact Or.inr ⟨⟨trivial,le_of_not_gt h⟩,hw⟩

/-- For any uniform upper bound on the pointwise failure probabilities, including
a supremum over the whole parameter class, the early event costs at most this
amount plus the best prior mass of a successful report on that event. -/
theorem prior_mass_le [IsProbabilityMeasure μ]
    (hp : Process P) (f : Estimator (View G m n p)) (l α a ε : ℝ) (c : Θ → ℝ)
    {x y : ℝ≥0∞} (hw : ∀ᵐ i ∂μ, x ≤ sampling (P i) m (win (P i) m l α a))
    (hf : ∀ᵐ i ∂μ, GraphSample.failure (dataLaw P m i) f (c i) ε ≤ y) :
    x ≤ y + maxSuccess μ P c ε (fun i => win (P i) m l α a) := by
  let u := fun i => success (P i) (c i) ε f (win (P i) m l α a)
  have : ∀ i, IsProbabilityMeasure (sampling (P i) m) := prob_sample hp m
  have hh : (∫⁻ _i, x ∂μ) ≤ ∫⁻ i, y + u i ∂μ := by
    refine lintegral_mono_ae ?_
    filter_upwards [hw,hf] with i hi hi'
    exact hi.trans ((fail_or_success _ f _ _ (win_meas _ _ _ _ _)).trans (add_le_add hi' le_rfl))
  rw [lintegral_add_left measurable_const,lintegral_const,lintegral_const,
    measure_univ,mul_one,mul_one] at hh
  exact hh.trans (add_le_add le_rfl (le_iSup_of_le f le_rfl))

end GraphClustering.Early
end
