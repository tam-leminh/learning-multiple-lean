module

public import GraphRule
public import InferenceNecessity

/-! Every randomized rule on the observations also acts on the enlarged experiment by discarding the auxiliary draws. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.Inference GraphClustering.PairTest GraphClustering.Replicate
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.GraphSample


variable {ℓ n p m : ℕ} [NeZero ℓ] {F : Classes ℓ} {P : Population ℓ}
variable {δ R B A K C D s t l : ℝ} {η : Param ℓ} {x : Graph n} {g : Cube.Given}
variable {B₁ B₂ b α : ℝ} {levels : ℕ → ℝ} {k : ℕ} {S : CandidateNet.Setup F B₁}
variable {Θ Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']


def pull {f : Ω' → Ω} (hf : Measurable f) (e : Estimator Ω) : Estimator Ω' where
  seed := e.seed
  random := e.random.comap f hf
  output := e.output ∘ Prod.map f id
  measurable := e.measurable.comp (hf.prodMap measurable_id)

theorem chance_pull {f : Ω' → Ω} (hf : Measurable f) (e : Estimator Ω)
    (M : Θ → Measure Ω') (c : Θ → ℝ) (t : ℝ) (x : Θ) [SFinite (M x)] :
    chance (fun y => (M y).map f) c t e x = chance M c t (pull hf e) x := by
  let E : Set (Ω × e.seed) := {w | |e.output w - c x| ≤ t}
  have hE : MeasurableSet E := measurableSet_le
    (continuous_abs.measurable.comp (e.measurable.sub measurable_const)) measurable_const
  change (Measure.map f (M x) ⊗ₘ e.random) E =
    (M x ⊗ₘ e.random.comap f hf) (Prod.map f id ⁻¹' E)
  rw [Measure.compProd_apply hE,
    Measure.compProd_apply (hE.preimage (hf.prodMap measurable_id)),
    lintegral_map (Kernel.measurable_kernel_prodMk_left hE) hf]
  rfl

theorem best_map [MeasurableSpace Θ] {f : Ω' → Ω} (hf : Measurable f)
    (μ : Measure Θ) (M : Θ → Measure Ω') [∀ x, SFinite (M x)] (c : Θ → ℝ) (t : ℝ) :
    best μ (fun x => (M x).map f) c t ≤ best μ M c t := by
  refine iSup_le fun e => le_iSup_of_le (pull hf e) ?_
  exact lintegral_mono fun x => (chance_pull hf e M c t x).le

omit [NeZero ℓ] in
theorem view_prob (P : Population ℓ) (m n p : ℕ)
    [IsProbabilityMeasure (Likelihood.drawLaw P n p)] :
    IsProbabilityMeasure (graphView P m n p) :=
  (Measure.isProbabilityMeasure_map_iff measurable_forget.aemeasurable).mp (graph_prob P m n p)

def ObservableFailure (g : Cube.Given) [MeasurableSpace Θ] (μ : Measure Θ)
    (θ : Θ → Population ℓ) : Prop :=
  ∀ m : ℕ, m < 2*Cube.dimension ℓ g → ∀ b : ℝ, 1 ≤ b →
    (∀ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) →
      Tendsto (fun n => ⨆ p : ℕ, ⨆ _ : Probe.Side n p b,
        best μ (fun x => law (θ x) m n p) (fun x => (θ x).covariance) (ε n))
        atTop (𝓝 0)) ∧
    (∀ p : ℕ → ℕ, (∀ᶠ n in atTop, Probe.Side n (p n) b) →
      ∀ f : ∀ n, Estimator (Data m n (p n)),
      ∀ᵐ x ∂μ, ¬∀ e : ℝ, 0 < e →
        Tendsto (fun n => chance (fun y => law (θ y) m n (p n))
          (fun y => (θ y).covariance) e (f n) x) atTop (𝓝 1))

omit [NeZero ℓ] in
theorem observable [MeasurableSpace Θ] {μ : Measure Θ} {θ : Θ → Population ℓ}
    (hθ : ∀ x, θ x ∈ F.atLevel 1) (h : Necessary ℓ g μ θ) :
    ObservableFailure g μ θ := by
  have hsize := F.size
  let _ : NeZero ℓ := ⟨by omega⟩
  intro m hm b hb
  obtain ⟨hs,ha⟩ := h m hm b hb
  have hv : ∀ᶠ n in atTop, ∀ p x, IsProbabilityMeasure (graphView (θ x) m n p) := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (4*F.R^2/F.δ))] with n hn p x
    have := original_prob (θ x) p F.positive (F.box _ (hθ x).1) hn
    exact view_prob (θ x) m n p
  constructor
  · intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hs ε hε)
      (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [hv] with n hn
    refine iSup_mono fun p => iSup_mono fun _ => ?_
    have : ∀ x, IsProbabilityMeasure (graphView (θ x) m n p) := hn p
    exact best_map measurable_forget μ (fun x => graphView (θ x) m n p)
      (fun x => (θ x).covariance) (ε n)
  · intro p hp f
    filter_upwards [ha p hp (fun n => pull measurable_forget (f n))] with x hx
    intro hc
    apply hx
    intro e he
    apply (hc e he).congr'
    filter_upwards [hv] with n hn
    have := hn (p n) x
    exact chance_pull measurable_forget (f n) (fun y => graphView (θ y) m n (p n))
      (fun y => (θ y).covariance) e x

end GraphClustering.GraphSample
end
