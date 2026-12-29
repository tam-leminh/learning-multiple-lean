module

public import SpikeLaw

/-! Lemma 30. A top right singular vector of the weighted rectangular observation has absolute cosine bounded away from zero. The argument is uniform over all choices in the top singular subspace. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real InnerProductSpace ContinuousLinearMap
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
open GraphClustering.Probe
namespace GraphClustering.Spike




variable {B ν A T s₀ : ℝ} {p : ℕ → ℕ}
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
variable {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
variable {K : ∀ n, Ω n → Op n} {x : ∀ n, Ω n → E n}
variable {w : ∀ n, Ω n → E (p n)} {Z : ∀ n, Ω n → Rect n (p n)}

/-- The spectral and moment assumptions in joint high-probability form.
The single bound B may be increased to cover both aspect ratios. -/
structure Assumptions (B A T : ℝ) (p : ℕ → ℕ) (μ : ∀ n, Measure (Ω n))
    (K : ∀ n, Ω n → Op n) (x : ∀ n, Ω n → E n)
    (w : ∀ n, Ω n → E (p n)) (Z : ∀ n, Ω n → Rect n (p n)) : Prop where
  large : 1 ≤ B
  law : ∀ n, Law (μ n) (K n) (x n) (w n) (Z n)
  aspect : ∀ᶠ n : ℕ in atTop, (n:ℝ) ≤ B*p n ∧ (p n:ℝ) ≤ B*n
  regular : ∀ η : ℝ, 0 < η → Tendsto
    (fun n => (μ n).real {ω | ¬ Controlled B A T η (K n ω,x n ω)}) atTop (𝓝 0)

/-- A single measurable event works simultaneously for all top vectors,
even in the case of repeated singular values. -/
theorem simultaneous (h : Assumptions B A T p μ K x w Z) (hs : Tuning ν A T s₀) :
    ∃ c : ℝ, 0 < c ∧ ∃ S : ∀ n, Set (Ω n),
      (∀ n, MeasurableSet (S n)) ∧ Tendsto (fun n => (μ n).real (S n)) atTop (𝓝 1) ∧
      ∀ᶠ n in atTop, ∀ ω ∈ S n, ∀ u : E (p n),
        Top s₀ (K n ω) (observation ν (x n ω) (w n ω) (Z n ω)) u →
        c * ‖w n ω‖ ≤ |⟪u,w n ω⟫| := by
  obtain ⟨L,η,hc⟩ := choice_exists h.large hs.strength hs.signal hs.second hs.low hs.high
  obtain ⟨δ,hd⟩ := small_exists hc.Llarge
  let S := fun n => {ω | ((K n ω,x n ω),w n ω,Z n ω) ∈ event B ν A T s₀ L η δ}
  have hm (n) : MeasurableSet (S n) :=
    (event_measurable n (p n) B ν A T L η δ hc.s₀pos).preimage (h.law n).sample_measurable
  refine ⟨cosine L δ,cosine_pos hc.Llarge hd,S,hm,?_,?_⟩
  · apply Metric.tendsto_nhds.mpr
    intro ε he
    have hp : 0 < ε/3 := by positivity
    filter_upwards [h.aspect,event_bound hc hd hp,(h.regular η hc.eta).eventually_lt_const hp]
      with n ha hn hg
    have hh : (μ n).real (S n)ᶜ < ε := by
      refine ((h.law n).prob_transfer hc.s₀pos (hn (p n) ha.1 ha.2)).trans_lt ?_
      linarith only [hg]
    rw [measureReal_compl (hm n),show (μ n).real Set.univ = 1 by simp [measureReal_def]] at hh
    rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr measureReal_le_one)]
    linarith only [hh]
  · filter_upwards [h.aspect,eventually_gt_atTop 0] with n ha hn ω hω u hu
    exact event_overlap hc hd hn ha.1 ha.2 hω hu.1 hu.2

/-- Lemma 30. The constant depends only on the deterministic bounds, the
chosen s₀ and the fixed parameters. The same constant works for every choice
of a leading unit right singular vector. -/
theorem lemma30 (h : Assumptions B A T p μ K x w Z) (hs : Tuning ν A T s₀) :
    ∃ c : ℝ, 0 < c ∧ ∀ u : ∀ n, Ω n → E (p n),
      (∀ᶠ n in atTop, ∀ᵐ ω ∂μ n,
        Top s₀ (K n ω) (observation ν (x n ω) (w n ω) (Z n ω)) (u n ω)) →
      Tendsto (fun n => (μ n).real {ω | c*‖w n ω‖ ≤ |⟪u n ω,w n ω⟫|}) atTop (𝓝 1) := by
  obtain ⟨c,hc,S,_,hS,hs'⟩ := simultaneous h hs
  refine ⟨c,hc,?_⟩
  intro u hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hS
    (tendsto_const_nhds (x := (1:ℝ))) ?_ (Eventually.of_forall (fun _ => measureReal_le_one))
  filter_upwards [hs',hu] with n hn hu'
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [hu'] with ω hω
  exact fun hω' => hn ω hω' (u n ω) hω

end GraphClustering.Spike
end
