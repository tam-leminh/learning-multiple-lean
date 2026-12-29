module

public import IntervalEstimate

/-! A common observation law with the restrictions of Proposition 29 and arbitrary further cuts. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Replicate
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Interval

variable {Θ Ω ι : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω]
variable {μ : Measure Θ} {Q : Measure Ω} {c : Θ → ℝ} {ε : ℝ} {B : IntervalPartition ι ε}
variable {G X : Type} [MeasurableSpace G] [MeasurableSpace X] {m n p d : ℕ}
variable {q : Measure G} {P : Θ → Experiment G X n p} {gap : Θ → Θ → ℝ}
variable {V b r l A η C W c₀ : ℝ} {t : Probe.Design b (probeTolerance r)} {κ : ℕ → ℝ}
variable {D : ι → View G m n p → ℝ≥0∞}


structure Family (μ : Measure Θ) (q : Measure G) (P : Θ → Experiment G X n p) (gap : Θ → Θ → ℝ)
    (m : ℕ) (t : Probe.Design b (probeTolerance r)) (l A η C W c₀ : ℝ) : Prop where
  laws : ∀ᵐ x ∂μ, (P x).context = q ∧ Experiment.Kept (P x) m t l A η
  pairs : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, Conclusion (P x) (P y) t m l (gap x y) r C A c₀ W

def full (P : Θ → Experiment G X n p) (m : ℕ) (t : Probe.Design b (probeTolerance r))
    (l A : ℝ) (κ : ℕ → ℝ) (x : Θ) : View G m n p → ℝ≥0∞ :=
  (P x).likelihood t l A κ

def constant (t : Probe.Design b (probeTolerance r)) (m : ℕ) (V A C : ℝ) :=
  max (shellConst m C (decayRate b r)) (fineConst t m C r (volumeConst b A)) * V

def upper (t : Probe.Design b (probeTolerance r)) (m n d : ℕ)
    (V A C l c₀ ε : ℝ) (κ : ℕ → ℝ) :=
  constant t m V A C * bound m d n (last l n) (clock l n) ε (surcharge m n b A c₀ l) κ

theorem Family.measurable (h : Family μ q P gap m t l A η C W c₀) (κ : ℕ → ℝ) :
    ∀ᵐ x ∂μ, Measurable (full P m t l A κ x) :=
  h.laws.mono fun _ hx => hx.2.measurable κ

theorem Family.estimate (h : Family μ q P gap m t l A η C W c₀)
    (hk : Cutoffs l n W κ) : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ,
    Estimates (product (reference q m n p) (full P m t l A κ) x y)
      m n (last l n) (gap x y) (clock l n) κ (shellConst m C (decayRate b r))
      (fineConst t m C r (volumeConst b A)) (surcharge m n b A c₀ l) := by
  filter_upwards [h.pairs,h.laws] with x hp hx
  filter_upwards [hp] with y hy
  rw [← hx.1]
  exact hy.2 κ hk κ

/-- Equality against every observation test is the density condition for the
jointly cut law. The multiplier g can use both the latent and observed data. -/
def Further (μ : Measure Θ) (q : Measure G) (P : Θ → Experiment G X n p)
    (c : Θ → ℝ) (B : IntervalPartition ι ε) (t : Probe.Design b (probeTolerance r))
    (l A : ℝ) (κ : ℕ → ℝ) (D : ι → View G m n p → ℝ≥0∞) :=
  (∀ i, Measurable (D i)) ∧
  ∃ g : Θ → (Fin m → G × X) → ArrayData m n p → ℝ≥0∞,
    (∀ x v Z, g x v Z ≤ 1) ∧
    ∀ i, ∀ f : View G m n p → ℝ≥0∞, Measurable f →
      (∫⁻ o, D i o * f o ∂reference q m n p) =
        ∫⁻ x in bin B c i, ∫⁻ v in initialSet (P x).gate m, ∫⁻ Z,
          g x v Z * ((P x).cut t l A κ (ctx v) (lat v,Z) *
            f (ctx v,Z + means (P x).model (lat v))) ∂standard m n p
            ∂iid m (P x).source ∂μ

theorem Family.dominated (h : Family μ q P gap m t l A η C W c₀)
    (hD : Further μ q P c B t l A κ D) :
    Dominated μ (reference q m n p) c B (full P m t l A κ) D := by
  obtain ⟨hm,g,hg,he⟩ := hD
  refine ⟨hm,fun i f hf => ?_⟩
  rw [he i f hf]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_of_ae h.laws] with x hx
  unfold full
  rw [← hx.1,hx.2.marginal κ f hf]
  exact lintegral_mono fun v => lintegral_mono fun Z => mul_le_of_le_one_left' (hg x v Z)

structure Size (b r A C l : ℝ) (n : ℕ) : Prop where
  design : 1 ≤ b
  rate : 0 < r
  scale : 1 ≤ A
  density : 0 < C
  nonneg : 0 ≤ clock l n
  horizon : 1 ≤ last l n

theorem Family.integrate [IsProbabilityMeasure μ] (h : Family μ q P gap m t l A η C W c₀)
    (hs : Size b r A C l n) (hp : Prior μ c gap d V)
    (he : 0 < ε) (he' : ε ≤ 1) (h0 : κ 0 = 0) (hk : Cutoffs l n W κ)
    (hD : Dominated μ (reference q m n p) c B (full P m t l A κ) D) :
    total (reference q m n p) D ≤ ENNReal.ofReal (upper t m n d V A C l c₀ ε κ) := by
  have hA := hs.scale
  have hv : 0 ≤ volumeConst b A := by unfold volumeConst; positivity
  exact interval_estimate hp hD (h.measurable κ) he he' h0 hs.horizon hs.nonneg
    (shellConst_pos m hs.density (rate_positive (zero_lt_one.trans_le hs.design) hs.rate))
    (fineConst_bounds t m hs.design hs.density hs.rate hv).1 (h.estimate hk)

theorem Family.further [IsProbabilityMeasure μ] (h : Family μ q P gap m t l A η C W c₀)
    (hs : Size b r A C l n) (hp : Prior μ c gap d V)
    (he : 0 < ε) (he' : ε ≤ 1) (h0 : κ 0 = 0) (hk : Cutoffs l n W κ)
    (hD : Further μ q P c B t l A κ D) :
    total (reference q m n p) D ≤ ENNReal.ofReal (upper t m n d V A C l c₀ ε κ) :=
  h.integrate hs hp he he' h0 hk (h.dominated hD)

/-- Uniform validity of the estimate. The partition, cutoffs and any extra
restrictions can vary with the two sample dimensions. -/
structure Valid (μ : Measure Θ) (q : Measure G) (P : Θ → Experiment G X n p)
    (c : Θ → ℝ) (gap : Θ → Θ → ℝ) (m d : ℕ) (t : Probe.Design b (probeTolerance r))
    (l V A η C W c₀ : ℝ) : Prop where
  prior : Prior μ c gap d V
  size : Size b r A C l n
  family : Family μ q P gap m t l A η C W c₀
  estimate : ∀ ε, 0 < ε → ε ≤ 1 → ∀ (ι : Type) (B : IntervalPartition ι ε),
    ∀ κ : ℕ → ℝ, κ 0 = 0 → Cutoffs l n W κ →
    ∀ D : ι → View G m n p → ℝ≥0∞, Further μ q P c B t l A κ D →
      total (reference q m n p) D ≤ ENNReal.ofReal (upper t m n d V A C l c₀ ε κ)

theorem valid [IsProbabilityMeasure μ] (hp : Prior μ c gap d V) (hs : Size b r A C l n)
    (h : Family μ q P gap m t l A η C W c₀) : Valid μ q P c gap m d t l V A η C W c₀ :=
  ⟨hp,hs,h,fun _ he he' _ _ _ h0 hk _ hD => h.further hs hp he he' h0 hk hD⟩

theorem size (hb : 1 ≤ b) (hr : 0 < r) (hA : 1 ≤ A) (hC : 0 < C) (h : 16 ≤ clock l n) :
    Size b r A C l n := ⟨hb,hr,hA,hC,by linarith,last_ge h⟩

end GraphClustering.Interval
end
