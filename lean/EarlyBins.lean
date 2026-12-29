module

public import EarlyIntegral

/-! A finite family of observable events and corresponding latent restrictions. The bound holds for every common randomization kernel. -/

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


def Covers (E : Experiment G X n p) (B : Set (Draw G X m n p)) (t : Probe.Design b (probeTolerance r))
    (l A : ℝ) (I : Finset ℕ) (H : ℕ → ℕ → ℝ) (U : ℕ → Set (View G m n p))
    (δ : ℝ≥0∞) : Prop :=
  ∃ D : Set (Draw G X m n p), MeasurableSet D ∧ sampling E m D ≤ δ ∧
    ∀ w ∈ B, w ∉ D → ∃ i ∈ I, w ∈ event E m t l A (H i) ∧ Few.observe E w ∈ U i

theorem cover_le {B : Set (Draw G X m n p)} {I : Finset ℕ}
    {H : ℕ → ℕ → ℝ} {U : ℕ → Set (View G m n p)} {δ : ℝ≥0∞}
    (h : Covers E B t l A I H U δ) (hf : E.Kept m t l A ξ) (hq : E.context = q)
    [IsProbabilityMeasure q] (hu : ∀ i ∈ I, MeasurableSet (U i))
    (f : Estimator (View G m n p)) (a ε : ℝ) :
    success E a ε f B ≤ δ +
      ∑ i ∈ I, ((reference q m n p ⊗ₘ f.random).withDensity
        (fun w => E.likelihood t l A (H i) w.1)) (favorable (U i) f a ε) := by
  obtain ⟨D,hD,hδ,hcross⟩ := h
  let F i := jointEvent E a ε (U i) f (event E m t l A (H i))
  have hh : jointEvent E a ε Set.univ f B ⊆ (Prod.fst ⁻¹' D) ∪ ⋃ i ∈ I, F i := by
    intro w hw
    by_cases he : w.1 ∈ D
    · exact Or.inl he
    obtain ⟨i,hi,hgood,hA⟩ := hcross w.1 hw.2 he
    exact Or.inr (Set.mem_iUnion₂.mpr ⟨i,hi,⟨⟨hA,hw.1.2⟩,hgood⟩⟩)
  have := sampling_prob hf
  refine (measure_mono hh).trans ((measure_union_le _ _).trans
    (add_le_add ((seeded_fst E f hD).le.trans hδ) ((measure_biUnion_finset_le I F).trans ?_)))
  exact sum_le_sum fun i hi => (seeded_charge hf hq (H i) (hu i hi) a ε f).le

def maxSuccess (μ : Measure Θ) (P : Θ → Experiment G X n p) (c : Θ → ℝ) (ε : ℝ)
    (B : Θ → Set (Draw G X m n p)) :=
  ⨆ f : Estimator (View G m n p), ∫⁻ x, success (P x) (c x) ε f (B x) ∂μ

theorem cover_bound [IsProbabilityMeasure q] [IsProbabilityMeasure μ]
    {B : Θ → Set (Draw G X m n p)} {I : Finset ℕ}
    {H : ℕ → ℕ → ℝ} {U : ℕ → Set (View G m n p)} {δ : ℝ≥0∞} {u : ℕ → ℝ≥0∞}
    (h : Valid μ q P c gap m d t l V A ξ C W c₀)
    (hp : Process P) (hc : Measurable c) (he : 0 < ε) (he' : ε ≤ 1)
    (hcover : ∀ᵐ x ∂μ, Covers (P x) (B x) t l A I H U δ)
    (hu : ∀ i ∈ I, MeasurableSet (U i))
    (hr : ∀ i ∈ I, reference q m n p (U i) ≤ u i)
    (hH : ∀ i ∈ I, H i 0 = 0 ∧ Cutoffs l n W (H i)) :
    maxSuccess μ P c ε B ≤ δ +
      ∑ i ∈ I, (4 * ENNReal.ofReal (upper t m n d V A C l c₀ ε (H i)) * u i) ^ (1/(2:ℝ)) := by
  refine iSup_le fun f => ?_
  let L i := Function.uncurry (full P m t l A (H i))
  let Q := reference q m n p
  let M i := charge Q (L i) c ε (U i) f
  have hm (i : ℕ) : Measurable (L i) := hp.mfull m t l A (H i)
  have hm' : ∀ i ∈ I, Measurable (M i) :=
    fun i hi => measurable_charge Q (hm i) hc ε (hu i hi) f
  refine le_trans (lintegral_mono_ae (g := fun x => δ + ∑ i ∈ I, M i x) ?_) ?_
  · filter_upwards [hcover,h.family.laws] with x hx hx'
    exact cover_le hx hx'.2 hx'.1 hu f (c x) ε
  rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one,
    lintegral_finsetSum I hm']
  refine add_le_add le_rfl (sum_le_sum fun i hi => ?_)
  let J := IntervalPartition.shifted 0 he
  have hJ := h.family.integrate h.size h.prior he he' (hH i hi).1 (hH i hi).2
    (dominated_likelihood (hm i) (Eventually.of_forall fun _ =>
      Eventually.of_forall fun _ => le_rfl) c J)
  refine (charge_bound (Q := Q) (μ := μ) (hm i) hc he (hu i hi) J f).trans
    (ENNReal.rpow_le_rpow ?_ (by norm_num))
  rw [mul_right_comm]
  exact mul_le_mul' (mul_le_mul_right hJ _) (hr i hi)

end GraphClustering.Early
end
