module

public import MatrixInputsCoordinate
public import InferenceLaws

/-! The actual observation law as a product of sources and Gaussian coordinate noise.
A conditional bound on the common event transfers to the original three-group experiment. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Three GraphClustering.Replicate GraphClustering.Probe GraphClustering.Angular GraphClustering.Inference
open scoped Classical ENNReal Topology RealInnerProductSpace
namespace GraphClustering.MatrixInputs

variable {m n p : ℕ} {b : ℝ} {r : Rows n} {θ ϕ ψ : Law}

def population (r : Rows n) (θ : Law) (x : Sources m n p) : ArrayData m n p :=
  fun i => M r θ (x i).2.1 (x i).2.2

def sampleView (r : Rows n) (θ : Law) (w : Sources m n p × ArrayData m n p) :
    View Unit m n p := (ctx w.1, w.2 + population r θ w.1)

def observe (r : Rows n) (θ : Law) (x : Sources m n p) (z : Sample m n p) :
    View Unit m n p := (ctx x, bundle z + population r θ x)

theorem measurable_population (r : Rows n) (θ : Law) :
    Measurable (population (m := m) (p := p) r θ) :=
  Measurable.of_eval fun i => mM r θ (measurable_pi_apply i).snd.fst
    (measurable_pi_apply i).snd.snd

theorem measurable_sampleView (r : Rows n) (θ : Law) :
    Measurable (sampleView (m := m) (p := p) r θ) := by
  have h : Measurable (ctx (m := m) (G := Unit) (X := E p × E n)) :=
    Measurable.of_eval fun i => (measurable_pi_apply i).fst
  exact (h.comp measurable_fst).prodMk
    (measurable_snd.add ((measurable_population r θ).comp measurable_fst))

theorem observation_law (r : Rows n) (θ : Law) (m p : ℕ) :
    MeasurePreserving (Function.uncurry (observe r θ))
      ((law m n p).prod (raw m n p)) (groupView r θ m p) := by
  have hp : MeasurePreserving (sampleView r θ)
      ((law m n p).prod (standard m n p)) (groupView r θ m p) :=
    ⟨measurable_sampleView r θ, rfl⟩
  let _ := source_probability m n p
  have hg := (MeasurePreserving.id (law m n p)).prod (bundle_law m n p)
  change MeasurePreserving (sampleView r θ ∘ Prod.map id bundle) _ _
  exact hp.comp hg

theorem measurable_observe (r : Rows n) (θ : Law) (x : Sources m n p) :
    Measurable (observe r θ x) := by
  change Measurable (Function.uncurry (observe r θ) ∘ Prod.mk x)
  exact (observation_law r θ m p).measurable.comp (measurable_prodMk_left (x := x))

theorem group_disintegrate (r : Rows n) (θ : Law)
    {B : Set (View Unit m n p)} (hB : MeasurableSet B) :
    groupView r θ m p B =
      ∫⁻ x, raw m n p (observe r θ x ⁻¹' B) ∂law m n p := by
  have hl := observation_law r θ m p
  rw [← hl.measure_preimage hB.nullMeasurableSet, Measure.prod_apply (hB.preimage hl.measurable)]
  rfl

theorem transfer (r : Rows n) (θ : Law) (hb : 1 ≤ b) (hs : Side n p b)
    {B : Set (View Unit m n p)} (hB : MeasurableSet B) {δ : ℝ≥0∞}
    (h : ∀ x ∈ good r m p b, raw m n p (observe r θ x ⁻¹' B) ≤ δ) :
    groupView r θ m p B ≤ cost m b n + δ := by
  let _ := source_probability m n p
  have hm := (measurable_good r m p b).compl
  rw [group_disintegrate r θ hB]
  calc
    _ ≤ ∫⁻ x, (good r m p b)ᶜ.indicator 1 x + δ ∂law m n p := by
      refine lintegral_mono fun x => ?_
      by_cases hx : x ∈ good r m p b
      · exact (h x hx).trans le_add_self
      · rw [Set.indicator_of_mem hx, Pi.one_apply]
        exact prob_le_one.trans le_self_add
    _ = law m n p (good r m p b)ᶜ + δ := by
      rw [lintegral_add_left (measurable_one.indicator hm), lintegral_indicator_one hm,
        lintegral_const, measure_univ, mul_one]
    _ ≤ _ := add_le_add_left (failure_bound r m hb hs) _

theorem observed_matrix (r : Rows n) (θ ϕ : Law) (x : Sources m n p)
    (c : ℕ → ℝ) (z : Sample m n p) (i : Fin m) :
    Cycle.noiseMatrix ((observe r θ x z).2 i).ofLp =
      Cycle.noiseMatrix (z i) + (coordinate r θ ϕ (x i) c).offset := by
  rw [coordinate_offset]
  rfl

theorem observed_value (r : Rows n) (θ ϕ : Law) (x : Sources m n p)
    (c : ℕ → ℝ) (D : ℕ) (z : Sample m n p) (i : Fin m) :
    Cycle.weightedScore D c (weight r ϕ) (Cycle.noiseMatrix ((observe r θ x z).2 i).ofLp) =
      (coordinate r θ ϕ (x i) c).value D (z i) := by
  rw [observed_matrix r θ ϕ x c]
  rfl

theorem conditional_mean [NeZero n] [NeZero p] (r : Rows n) (θ ϕ : Law)
    (x : Latent n p) (c : ℕ → ℝ) (D : ℕ) :
    (∫ z, (coordinate r θ ϕ x c).value D z ∂Cycle.noise (Fin n × Fin p)) =
      Cycle.weightedMean D c (level r θ ϕ x) := by
  rw [← coordinate_level r θ ϕ x c]
  exact Cycle.integral_weightedScore D c (weight r ϕ) θ.positive.le _ _

end GraphClustering.MatrixInputs
end
