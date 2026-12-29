module

public import Theorem4Curve

/-! The intermediate Bayes risk limit in the proof of Theorem 4(i). The prior uses one common cube for all levels. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.Inference GraphClustering.PairTest GraphClustering.Replicate GraphClustering.Early GraphClustering.Interval GraphClustering.Cube GraphClustering.SearchLimit
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.GraphSample


variable {ℓ n p m : ℕ} [NeZero ℓ] {F : Classes ℓ} {P : Population ℓ}
variable {δ R B A K C D s t l : ℝ} {η : Param ℓ} {x : Graph n} {g : Cube.Given}
variable {i j : Fin ℓ} {U : Set (Cube.Coords ℓ)} {z x : Point i j g}
variable {r a u δ₀ B₀ B₁ B₂ b α w ξ T : ℝ} {levels : ℕ → ℝ}
variable {h : Region P a u U z r K}


def bayes (h : Region P a u U z r K) (m n p : ℕ) (l t : ℝ) :=
  ⨅ f : Estimator (GraphSample.Data m n p),
    ∫⁻ x, failure (law (h.pop l x) m n p) f (h.pop l x).covariance t ∂uniform z r

omit [NeZero ℓ] in
theorem bayes_tail {E : Degree.Param ℓ} (he : E ∈ F.support) (hp : P.η = E)
    (h : Region P (F.lower E) (F.upper E) U z r K) (hl : 0 < l) (m n p : ℕ) (t : ℝ) :
    bayes h m n p l t ≤ tail F g m n p l t := by
  let _ := uniform_prob z h.radius
  refine le_iInf fun f => iInf_le_of_le (f (information P g l)) ?_
  let y := ⨆ Q, ⨆ _ : Q ∈ F.atLevel l,
    failure (law Q m n p) (f (CandidateNet.supplied g Q)) Q.covariance t
  refine (lintegral_mono (g := fun _ => y) ?_).trans (by simp [y])
  intro x
  refine le_iSup_of_le (h.pop l x) (le_iSup_of_le (at_level he hp h hl x) ?_)
  rw [common_info]

theorem failure_meas {Θ Ω : Type} [MeasurableSpace Θ] [MeasurableSpace Ω]
    {ν : Θ → Measure Ω} [∀ x, IsProbabilityMeasure (ν x)] {c : Θ → ℝ}
    (hn : Measurable ν) (hc : Measurable c) (e : ℝ) (f : Estimator Ω) :
    Measurable (fun x => failure (ν x) f (c x) e) := by
  convert (measurable_const (a := (1:ℝ≥0∞)) |>.sub (chance_meas hn hc e f)) using 1
  funext x
  simp only [Pi.sub_apply]
  have hS : MeasurableSet {w | |f.output w - c x| ≤ e} := measurableSet_le
    (continuous_abs.measurable.comp (f.measurable.sub_const _)) measurable_const
  rw [Inference.chance,← prob_compl_eq_one_sub hS]
  simp [failure,Set.compl_ofPred]

theorem bayes_lower (hij : i < j) (hm : m = 2*dimension ℓ g)
    (e : Limits h δ T δ₀ B₀ B₁ B₂) (hb : 1 ≤ b)
    (hl : Tendsto levels atTop (𝓝 1)) (hu : ∀ᶠ n in atTop, levels n ≤ 1)
    (hα : 0 < α) (hα' : α < 1) (hw : 0 < w) (hξ : 0 < ξ) (hξ' : ξ < 1) :
    ∀ᶠ n in atTop, ∀ p, Probe.Side n p b →
      Early.target α w ξ - ENNReal.ofReal (5*ξ) ≤
        bayes h m n p (levels n) (threshold α levels n) := by
  have hm' := Early.nonzero hij hm
  let _ : NeZero m := ⟨hm'.ne'⟩
  let _ := uniform_prob z h.radius
  obtain ⟨D,c,_,_,_,_,ha⟩ := with_guarantee m hb e
  obtain ⟨A,hA⟩ := ha.exists
  obtain ⟨_,hv⟩ := hA 1 zero_lt_one le_rfl levels (critical_below hl hu)
    ξ hξ hξ' 1 zero_lt_one
  have hw' := (graph_limits b δ T D).2.1
  filter_upwards [hv,joint_bound hij hm e hb hl hu hα hα' hw hξ hξ',
    score_ahead hm' hl (hb.trans hw') hα hα' w hξ,
    hl.eventually_const_le (by norm_num : (1:ℝ)/2 < 1),hu,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (12*Reference.cap δ T))]
    with n hv' hj hms hl' hu' hn
  intro p hp
  let E := Interval.graph h (levels n) n p δ T B₁ B₂ D c (ξ/m)
  have hu₂ : levels n ≤ 2 := by linarith only [hu']
  have hpr := Few.graph_process e hl' hu₂ hn D c (ξ/m) p
  have hle := (early_eq h m n p B₂ (levels n) α w δ T B₁ D c (ξ/m)).symm.trans_le (hj p hp).1
  refine le_iInf fun f => tsub_le_iff_right.mpr ?_
  let f' := pull (measurable_forget (ℓ := ℓ)) f
  let t := threshold α levels n
  let v x := Early.success (E x) (Interval.coord x) t f' (win (E x) m (levels n) α w)
  have : ∀ x, IsProbabilityMeasure (dataLaw E m x) := prob_law hpr m
  have hmF := failure_meas (mlaw hpr m) h.prior.target t f'
  have hF : (∫⁻ x, failure (dataLaw E m x) f' (Interval.coord x) t ∂uniform z r) =
      ∫⁻ x, failure (law (h.pop (levels n) x) m n p) f
        (h.pop (levels n) x).covariance t ∂uniform z r := by
    apply lintegral_congr_ae
    filter_upwards [in_cube z r] with x hx
    rw [h.target hx]
    exact (failure_pull measurable_forget f (dataLaw E m x) _ _).symm
  refine le_trans (b := (∫⁻ x, failure (dataLaw E m x) f' (Interval.coord x) t ∂uniform z r)
    + ∫⁻ x, v x ∂uniform z r) ?_ (add_le_add hF.le ((le_iSup_of_le f' le_rfl).trans hle))
  rw [← lintegral_add_left hmF]
  refine le_trans (b := ∫⁻ _x, Early.target α w ξ ∂uniform z r) (by simp) ?_
  refine lintegral_mono_ae ?_
  filter_upwards [(hv' p hp).1.family.laws,in_cube z r] with x hx hx'
  have hs := Replicate.Side.mono hp hw'
  have hr := win_mass hx.2 (Few.graph_weights e hl' hu₂ hx' b D c (ξ/m) n p) hs (hms hs)
  have : IsProbabilityMeasure (Few.sampling (E x) m) := prob_sample hpr m x
  exact hr.trans (fail_or_success (E x) f' _ t (win_meas _ _ _ _ _))

theorem bayes_curve {E : Degree.Param ℓ} (he : E ∈ F.support) (hp : P.η = E)
    (hij : i < j) (h : Region P (F.lower E) (F.upper E) U z r K)
    (hm : m = 2 * dimension ℓ g) (hb : 1 ≤ b)
    (hl : Tendsto levels atTop (𝓝 1)) (hu : ∀ᶠ n in atTop, levels n ≤ 1)
    (hα : 0 < α) (hα' : α < 1)
    {ps : ℕ → ℕ} (hps : ∀ᶠ n in atTop, Probe.Side n (ps n) b) :
    Tendsto (fun n => bayes h m n (ps n) (levels n) (threshold α levels n))
      atTop (𝓝 (curve α)) := by
  obtain ⟨δ,T,δ₀,B₀,B₁,B₂,e⟩ := h.limits
  obtain ⟨_,hf⟩ := theorem4_curve F hm
  have hm' := (hf b hb ps hps levels hl hu α hα hα').1
  refine tendsto_of_le_liminf_of_limsup_le ?_ ?_
  · apply le_of_tendsto (price_limit hα hα')
    filter_upwards [eventually_mem_nhdsWithin,
      (show ∀ᶠ x in 𝓝[>] (0:ℝ), x < 1 from
        (gt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds)] with ξ hξ hξ'
    refine le_liminf_of_le (h := ?_)
    filter_upwards [bayes_lower hij hm e hb hl hu hα hα' hξ hξ hξ',hps] with n hn hp'
    exact hn (ps n) hp'
  · refine le_trans ?_ hm'.limsup_eq.le
    exact limsup_le_limsup ((hl.eventually_const_lt zero_lt_one).mono fun _ hv =>
      bayes_tail he hp h hv _ _ _ _)

end GraphClustering.GraphSample
end
