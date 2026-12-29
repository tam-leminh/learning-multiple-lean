module

public import GraphEstimate

/-! Rules use only the observed graphs and features and exactly the designated side information. Projection handles all sample counts above the minimum. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.Inference GraphClustering.PairTest GraphClustering.Replicate
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.GraphSample


variable {ℓ n p m : ℕ} [NeZero ℓ] {F : Classes ℓ} {P : Population ℓ}
variable {δ R B A K C D s t l : ℝ} {η : Param ℓ} {x : Graph n} {g : Cube.Given}
variable {B₁ B₂ b α : ℝ} {levels : ℕ → ℝ} {k : ℕ} {S : CandidateNet.Setup F B₁}


abbrev Rule (m : ℕ) := CandidateNet.Info → ∀ n p, Estimator (Data m n p)

def failure {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (e : Estimator Ω)
    (c t : ℝ) : ℝ≥0∞ := (μ ⊗ₘ e.random) {w | t < |e.output w - c|}

def risk (F : Classes ℓ) (g : Cube.Given) (f : Rule m) (b : ℝ) (n : ℕ) (l t : ℝ) : ℝ≥0∞ :=
  ⨆ p, ⨆ _ : Probe.Side n p b, ⨆ P, ⨆ _ : P ∈ F.atLevel l,
    failure (law P m n p) (f (CandidateNet.supplied g P) n p) P.covariance t

def Uniform (F : Classes ℓ) (g : Cube.Given) (f : Rule m) (l : ℝ) : Prop :=
  ∀ b : ℝ, 1 ≤ b → ∀ t : ℝ, 0 < t → Tendsto (fun n => risk F g f b n l t) atTop (𝓝 0)

omit [NeZero ℓ] in
theorem risk_antitone (F : Classes ℓ) (g : Cube.Given) (f : Rule m) (b : ℝ) (n : ℕ) (l : ℝ) :
    Antitone (risk F g f b n l) := by
  intro t u h
  exact iSup_mono fun _ => iSup_mono fun _ => iSup_mono fun _ => iSup_mono fun _ =>
    measure_mono fun _ hy => lt_of_le_of_lt h hy

omit [NeZero ℓ] in
theorem graph_prob (P : Population ℓ) (m n p : ℕ)
    [IsProbabilityMeasure (Likelihood.drawLaw P n p)] :
    IsProbabilityMeasure (law P m n p) := by
  have hz : IsProbabilityMeasure (Cycle.ScaleData.law m n p) :=
    Coupling.blocks_prob (Fin m) n (Fin p)
  have ho := observe_preserving P m n p
  rw [← ho.map_eq]
  exact (Measure.isProbabilityMeasure_map_iff ho.measurable.aemeasurable).mpr inferInstance

omit [NeZero ℓ] in
theorem law_first (P : Population ℓ) (n p : ℕ) (h : k ≤ m)
    [IsProbabilityMeasure (Likelihood.drawLaw P n p)] :
    MeasurePreserving (MatrixSearch.General.firstView h) (law P m n p) (law P k n p) := by
  have hp : IsProbabilityMeasure (graphSource P n p) :=
    (Measure.isProbabilityMeasure_map_iff mencode.aemeasurable).mpr inferInstance
  have hf := MatrixSearch.General.observe_first (graphSource P n p) h (mgraphSignal P)
  refine ⟨MatrixSearch.General.measurable_firstView h,?_⟩
  unfold law
  rw [Measure.map_map (MatrixSearch.General.measurable_firstView h) measurable_forget]
  change Measure.map (forget ∘ MatrixSearch.General.firstView h) _ = _
  rw [← Measure.map_map measurable_forget hf.measurable]
  exact congrArg (fun μ => Measure.map forget μ) hf.map_eq

def procedure [NeZero k] (S : CandidateNet.Setup F B₁) (B₂ : ℝ)
    (g : Cube.Given) (h : k ≤ m) : Rule m :=
  fun a n _ => {
    seed := Fin k → Seed n
    random := Kernel.const _ (iid k (coins n))
    output := GraphSearch.estimate S B₂ g a ∘ complete F ∘
      Prod.map (MatrixSearch.General.firstView h) id
    measurable := (GraphSearch.measurable_estimate S B₂ g a).comp
      ((measurable_complete F).comp
        ((MatrixSearch.General.measurable_firstView h).prodMap measurable_id)) }

theorem procedure_failure [NeZero k] (S : CandidateNet.Setup F B₁) (B₂ : ℝ)
    (g : Cube.Given) (h : k ≤ m) (P : Population ℓ) (n p : ℕ) (t : ℝ)
    [IsProbabilityMeasure (Likelihood.drawLaw P n p)] :
    failure (law P m n p) (procedure S B₂ g h (CandidateNet.supplied g P) n p) P.covariance t =
      (law P k n p).prod (iid k (coins n)) (complete F ⁻¹' error S B₂ g P t) := by
  have := graph_prob P m n p
  have hf := (law_first P n p h).prod (MeasurePreserving.id (iid k (coins n)))
  change (law P m n p ⊗ₘ Kernel.const _ (iid k (coins n)))
    (Prod.map (MatrixSearch.General.firstView h) id ⁻¹' (complete F ⁻¹' error S B₂ g P t)) = _
  rw [Measure.compProd_const]
  exact hf.measure_preimage
    ((measurable_error S B₂ g P t).preimage (measurable_complete F)).nullMeasurableSet

theorem procedure_risk [NeZero k] (S : CandidateNet.Setup F B₁) (B₂ : ℝ)
    (g : Cube.Given) (h : k ≤ m) (b : ℝ) :
    ∀ᶠ n in atTop, ∀ l t : ℝ,
      risk F g (procedure S B₂ g h) b n l t = searchRisk k S B₂ g b n l t := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (4*F.R^2/F.δ))] with n hn l t
  refine iSup_congr fun p => iSup_congr fun _ => iSup_congr fun P => iSup_congr fun hP => ?_
  have := original_prob P p F.positive (F.box P.η hP.1) hn
  exact procedure_failure S B₂ g h P n p t

theorem procedure_curve [NeZero k] (S : CandidateNet.Setup F B₁) (hB : B₁ < B₂) (hB' : B₂ < 1)
    (hk : k = 2 * Cube.dimension ℓ g) (h : k ≤ m) (hb : 1 ≤ b)
    (hA : 0 < A) (hw : CandidateNet.Window levels A) (hα : 0 < α) (hα' : α < 1) :
    limsup (fun n => risk F g (procedure S B₂ g h) b n (levels n)
      (exp (-α * clock (levels n) n))) atTop ≤ ENNReal.ofReal ((2 / π) * arcsin √α) := by
  refine le_trans ?_ (lemma7_i S hB hB' hk hb hA hw hα hα')
  exact limsup_le_limsup ((procedure_risk S B₂ g h b).mono fun _ h' => (h' _ _).le)

def ArcBound (F : Classes ℓ) (g : Cube.Given) (f : Rule m) : Prop :=
  ∀ b : ℝ, 1 ≤ b → ∀ A : ℝ, 0 < A → ∀ levels : ℕ → ℝ, CandidateNet.Window levels A →
    ∀ α : ℝ, 0 < α → α < 1 →
      limsup (fun n => risk F g f b n (levels n)
        (exp (-α * clock (levels n) n))) atTop ≤ ENNReal.ofReal ((2 / π) * arcsin √α)

omit [NeZero ℓ] in
theorem ArcBound.uniform {f : Rule m} (hf : ArcBound F g f) : Uniform F g f 1 := by
  intro b hb t ht
  have hw : CandidateNet.Window (fun _ => 1) 1 := by
    refine ⟨tendsto_const_nhds,Eventually.of_forall fun n => ?_⟩
    rw [sub_self,max_self,one_mul]
    exact Real.rpow_nonneg (div_nonneg (log_natCast_nonneg n) (Nat.cast_nonneg n)) _
  exact MatrixSearch.General.uniform_consistency (clock_inf hw.1)
    (fun n => risk_antitone F g f b n 1) (hf b hb 1 one_pos _ hw) ht

omit [NeZero ℓ] in
theorem minimum_pos (F : Classes ℓ) (g : Cube.Given) : 0 < 2 * Cube.dimension ℓ g := by
  have := F.size
  unfold Cube.dimension
  omega

omit [NeZero ℓ] in
/-- A single estimator works throughout the window in Lemma 7(i), for any fixed aspect bound. -/
theorem curve_rule (F : Classes ℓ) (g : Cube.Given) (h : 2 * Cube.dimension ℓ g ≤ m) :
    ∃ f : Rule m, ArcBound F g f := by
  have hs := F.size
  let _ : NeZero ℓ := ⟨by omega⟩
  let _ : NeZero (2 * Cube.dimension ℓ g) := ⟨(minimum_pos F g).ne'⟩
  obtain ⟨B₁,h₁,h₁'⟩ := exists_between F.limit_lt
  obtain ⟨B₂,h₂,h₂'⟩ := exists_between h₁'
  obtain ⟨S⟩ := CandidateNet.setup F h₁ h₁'
  exact ⟨procedure S B₂ g h,fun _ hb _ hA _ hw _ hα hα' =>
    procedure_curve S h₂ h₂' rfl h hb hA hw hα hα'⟩

end GraphClustering.GraphSample
end
