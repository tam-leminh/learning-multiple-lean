module

public import RiskIntervals
public import RiskRetained
public import RiskFamily

/-! The retained probability and the sharp pair prices give the required restricted second moment. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Replicate GraphClustering.Interval GraphClustering.Few GraphClustering.Inference GraphClustering.Cycle
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.BoundaryRisk

variable {m n p j J d : ℕ}
variable {b a T A C c B R F H K V W D Δ ε η ξ r L u : ℝ}
variable {Θ Ω ι G X : Type} [MeasurableSpace Θ] [MeasurableSpace Ω] [MeasurableSpace G]
variable [MeasurableSpace X] {P : Θ → Experiment G X n p} {q : Measure G}
variable {μ : Measure Θ} {v : Θ → ℝ} {gap : Θ → Θ → ℝ} {κ : ℕ → ℝ}
variable {t : Probe.Design B (probeTolerance r)} {γ : ℝ}


def Affordable (m n d : ℕ) (a V H R γ ε : ℝ) :=
  ∀ {Θ Ω ι : Type} [MeasurableSpace Θ] [MeasurableSpace Ω]
    {μ : Measure Θ} [IsProbabilityMeasure μ] {Q : Measure Ω}
    {c : Θ → ℝ} {gap : Θ → Θ → ℝ} {A : IntervalPartition ι ε}
    {L : Θ → Ω → ℝ≥0∞} {D : ι → Ω → ℝ≥0∞},
    Prior μ c gap d V → Dominated μ Q c A L D → (∀ᵐ x ∂μ, Measurable (L x)) →
    (∀ᵐ x ∂μ, ∀ᵐ y ∂μ, Estimates (product Q L x y) m n (last 1 n) (gap x y)
      (clock 1 n) (Paired.cutoff 0 a) (H / clock 1 n) R 0) →
      total Q D ≤ ENNReal.ofReal (γ / clock 1 n)

theorem afford (hm : m = 2*d) (ha : 100 + 8*(m:ℝ) ≤ a) (hH : 0 < H) (hR : 0 < R)
    (hV : 0 < V) (hγ : 0 < γ) :
    ∃ ε, 0 < ε ∧ ε ≤ 1 ∧ ∀ᶠ n in atTop, Affordable m n d a V H R γ ε :=
  RiskIntervals.small_total hm ha hH hR hV hγ

variable [Fintype G] [MeasurableSingletonClass G]

theorem restricted [IsProbabilityMeasure μ] [IsProbabilityMeasure q]
    (h : Valid μ q P v gap m d t 1 V A η C 1 1)
    (hp : Process P)
    (hr : ∀ᵐ x ∂μ, ENNReal.ofReal ξ ≤ sampling (P x) m (event (P x) m t 1 A κ))
    (hu : Affordable m n d a V H R γ ε)
    (hs : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, Estimates (product (reference q m n p) (full P m t 1 A κ) x y)
      m n (last 1 n) (gap x y) (clock 1 n) (Paired.cutoff 0 a) (H / clock 1 n) R 0) :
    Few.Small μ q P v m t 1 A κ ε (1-ξ) (γ / clock 1 n) := by
  have hm : Measurable (Function.uncurry (full P m t 1 A κ)) := hp.mfull m t 1 A κ
  refine ⟨hp,inferInstance,hp.mevent m t 1 A κ,hp.mloss m t 1 A κ,?_,hm,?_,?_⟩
  · refine le_trans (lintegral_mono_ae (g := fun _ => ENNReal.ofReal (1-ξ)) ?_) (by simp)
    filter_upwards [h.family.laws,hr] with x hx hx'
    exact RiskRetained.excluded hx.2 hx'
  · filter_upwards [h.family.laws] with x hx
    rw [← hx.1]
    exact event_density hx.2 κ
  intro ι B
  exact hu h.prior
    (dominated_likelihood hm (Eventually.of_forall fun _ => Eventually.of_forall fun _ => le_rfl)
      v B) (h.family.measurable κ) hs

end GraphClustering.BoundaryRisk
end
