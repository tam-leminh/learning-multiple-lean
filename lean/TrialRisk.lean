module

public import Lemma14

/-! Inverse geometry converts the first accepted profile into the clipped covariance estimate. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.TrialSearch
open Degree LocalLaw Inference

variable {ℓ n p k : ℕ} [NeZero ℓ] {F : Classes ℓ} {P : Population ℓ}
    {B₁ B₂ C D c l b Λ K r B R r₀ c₂ : ℝ} {t : Params}

variable {a : Plan F}

def Plan.factor (a : Plan F) (c₂ : ℝ) :=
  max (a.K+1+ℓ) (a.setup.U*a.setup.V*(a.K+2*√c₂))

omit [NeZero ℓ] in
theorem Plan.factor_pos (a : Plan F) (c₂ : ℝ) : 0 < a.factor c₂ :=
  lt_of_lt_of_le (by linarith [a.cap] : 0 < a.K+1+ℓ) (le_max_left _ _)

theorem Plan.clipped (a : Plan F) (Λ c₂ : ℝ) (w : a.Data n p) :
    |a.output Λ c₂ w| ≤ 1 := ShortSearch.clip_le _

theorem Plan.abstain (a : Plan F) (Λ c₂ : ℝ) (w : a.Data n p)
    (hw : a.slot Λ c₂ w = none) : a.output Λ c₂ w = 0 := by
  change report F (w.1.1 0) (a.slot Λ c₂ w) = _
  rw [hw]
  norm_num [report,ShortSearch.clip]

theorem Plan.Valid.covariance (h : a.Valid Λ c₂ b n)
    (hc₂ : 1 ≤ c₂) (hP : P ∈ F.atLevel l) {w : a.Data n p}
    (hw : a.Verified Λ c₂ P l w) :
    |a.output Λ c₂ w - P.covariance| ≤ a.factor c₂ * √(rho n) := by
  obtain ⟨i,hi,hk,hfit,hgap⟩ := h.returns hw
  let ξ := CandidateNet.fit F (w.1.1 0)
  have ht := CandidateNet.target_error a.setup.control a.setup.stats a.setup.profiles
    F.strong_lt (CandidateNet.original F hP).box hw.2.1 (GraphInputs.true_valid a.setup hP) hk.valid
  rw [P.covariance_eq,dist_comm] at ht
  change |report F (w.1.1 0) (a.slot Λ c₂ w) - P.covariance| ≤ _
  rw [hi]
  change |ShortSearch.clip (Degree.covariance ξ (candidate ξ i.2)) - P.covariance| ≤ _
  refine (ShortSearch.clip_error _ _ (ShortSearch.covariance_le P)).trans ?_
  rw [abs_sub_comm]
  have hp := zero_le_one.trans a.setup.control
  have hq := zero_le_one.trans a.setup.factor
  exact ht.trans ((mul_le_mul_of_nonneg_left (add_le_add hfit hgap.le) (mul_nonneg hp hq)).trans
    ((covariance_rate a.cap a.setup.control a.setup.factor hc₂ h.noise).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sqrt_nonneg _))))

theorem Plan.Valid.risk (h : a.Valid Λ c₂ b n) (hc₂ : 1 ≤ c₂)
    (hs : Probe.Side n p b) (hP : P ∈ F.atLevel l)
    (hl : c₂*rho n ≤ l-1) (hu : l ≤ Λ) :
    1 - a.factor c₂/(n:ℝ)^2 ≤ (a.sample P n p).real
      {w | |a.output Λ c₂ w - P.covariance| ≤ a.factor c₂ * √(rho n)} := by
  have := (h.bound p hs P l hP hl hu).1
  exact le_trans (sub_le_sub_left (div_le_div_of_nonneg_right (le_max_left _ _) (sq_nonneg _)) _)
    ((h.probability hs hP hl hu).trans (measureReal_mono fun _ hw => h.covariance hc₂ hP hw))

/-- A rule in the one-network decision experiment. Its information
argument is unused, even when side information is offered. -/
def Plan.rule (a : Plan F) (Λ c₂ : ℝ) : GraphSample.Rule 1 :=
  fun _ n p => {
    seed := Seed ℓ n p a.k a.B₂
    random := Kernel.const _ (seedLaw ℓ n p a.k a.B₂)
    output := a.output Λ c₂
    measurable := a.measurable Λ c₂ }

theorem Plan.Valid.uniform_risk (h : a.Valid Λ c₂ b n) (hc₂ : 1 ≤ c₂)
    (g : Cube.Given) (hn : 4*F.R^2/F.δ ≤ n) (hl : c₂*rho n ≤ l-1) (hu : l ≤ Λ) :
    GraphSample.risk F g (a.rule Λ c₂) b n l (a.factor c₂ * √(rho n)) ≤
      ENNReal.ofReal (a.factor c₂/(n:ℝ)^2) := by
  refine iSup_le fun p => iSup_le fun hs => iSup_le fun P => iSup_le fun hP => ?_
  have := GraphSample.original_prob P p F.positive (F.box _ hP.1) hn
  have := GraphSample.graph_prob P 1 n p
  change (GraphSample.law P 1 n p ⊗ₘ Kernel.const _ (seedLaw ℓ n p a.k a.B₂))
    {w | a.factor c₂ * √(rho n) < |a.output Λ c₂ w - P.covariance|} ≤ _
  rw [Measure.compProd_const]
  refine le_trans (measure_mono ?_) (((h.bound p hs P l hP hl hu).2).trans
    (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (le_max_left _ _) (sq_nonneg _))))
  intro w hw hv
  exact not_lt_of_ge (h.covariance hc₂ hP hv) hw

theorem Plan.Valid.steps_le (h : a.Valid Λ c₂ b n) : TrialSearch.steps a.t n (dyadic c₂ n) ≤ n := by
  have hr : dyadic c₂ n ≤ 1 := by linarith [h.small]
  have hh := mul_le_mul_of_nonneg_right a.steps
    (show 0 ≤ (n:ℝ)*dyadic c₂ n^2 by positivity)
  apply Nat.floor_le_of_le
  linarith only [hh,mul_le_mul_of_nonneg_left (pow_le_one₀ h.positive.le hr (n := 2))
    (Nat.cast_nonneg n)]

theorem statistical (F : Classes ℓ) (hb : 1 ≤ b) (hΛ : 1 ≤ Λ) :
    ∃ a : Plan F, ∀ᶠ c₂ : ℝ in atTop, ∃ C : ℝ, 0 < C ∧
      ∀ᶠ n : ℕ in atTop, a.Valid Λ c₂ b n ∧
      ∀ l : ℝ, c₂*(log n/n)^(1/3:ℝ) ≤ l-1 → l ≤ Λ →
        (∀ p, Probe.Side n p b → ∀ (P : Population ℓ), P ∈ F.atLevel l →
          1-C/(n:ℝ)^2 ≤ (a.sample P n p).real
            {w | |a.output Λ c₂ w - P.covariance| ≤ C*√((log n/n)^(1/3:ℝ))}) ∧
        (∀ g : Cube.Given, GraphSample.risk F g (a.rule Λ c₂) b n l
          (C*√((log n/n)^(1/3:ℝ))) ≤ ENNReal.ofReal (C/(n:ℝ)^2)) := by
  obtain ⟨a,ha⟩ := lemma14 F hb hΛ
  refine ⟨a,?_⟩
  filter_upwards [ha] with c₂ h
  refine ⟨a.factor c₂,a.factor_pos c₂,?_⟩
  filter_upwards [h.2,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (4*F.R^2/F.δ))] with n hn hg
  rw [← Replicate.rho_eq hn.1.hn]
  exact ⟨hn.1,fun l hl hu =>
    ⟨fun _ hs _ hP => hn.1.risk h.1 hs hP hl hu, fun g => hn.1.uniform_risk h.1 g hg hl hu⟩⟩

end GraphClustering.TrialSearch
end
