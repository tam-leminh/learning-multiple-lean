module

public import TrialSeparation
public import TrialCalibration

/-! One simultaneous guarantee on the observed graph, features and independent search seed. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.TrialSearch
open Degree LocalLaw Inference

variable {ℓ n p k : ℕ} [NeZero ℓ] {F : Classes ℓ} {P : Population ℓ}
    {B₁ B₂ C D c l b Λ K r B R r₀ c₂ : ℝ} {t : Params}

/-- The implementation data are fixed for the class. None depends on
the unknown signal level, the observations, or the two dimensions. -/
structure Plan (F : Classes ℓ) where
  B₁ : ℝ
  B₂ : ℝ
  K : ℝ
  t : Params
  k : ℕ
  j : ℕ
  setup : CandidateNet.Setup F B₁
  middle : B₁ < B₂
  upper : B₂ < 1
  cap : 1 ≤ K
  steps : t.β ≤ 1

variable (a : Plan F)

/-- A single raw observation and a finite independent seed, including
the color bits, the quantized posterior and the Gaussian draws. -/
abbrev Plan.Data (n p : ℕ) := Raw n p × Seed ℓ n p a.k a.B₂

def Plan.sample (P : Population ℓ) (n p : ℕ) : Measure (a.Data n p) :=
  (GraphSample.law P 1 n p).prod (seedLaw ℓ n p a.k a.B₂)

def Plan.slot (Λ c₂ : ℝ) (w : a.Data n p) : Option (Slot ℓ n) :=
  pick F a.B₁ a.B₂ a.K Λ (dyadic c₂ n) a.t (complete F w)

def Plan.output (Λ c₂ : ℝ) (w : a.Data n p) : ℝ :=
  estimator F a.B₁ a.B₂ a.K Λ (dyadic c₂ n) a.t w.1 w.2

def Plan.Verified (Λ c₂ : ℝ) (P : Population ℓ) (l : ℝ) (w : a.Data n p) :=
  correct F a.B₁ a.K Λ (dyadic c₂ n) P l (w.1.1 0) (a.slot Λ c₂ w)

theorem Plan.measurable (Λ c₂ : ℝ) : Measurable (a.output (n := n) (p := p) Λ c₂) :=
  measurable_estimator F a.B₁ a.B₂ a.K Λ (dyadic c₂ n) a.t

theorem Plan.verified_measurable (Λ c₂ : ℝ) (P : Population ℓ) (l : ℝ) :
    MeasurableSet {w : a.Data n p | a.Verified Λ c₂ P l w} :=
  (measurable_complete F) (measurable_event F a.B₁ a.B₂ a.K Λ (dyadic c₂ n) a.t
    (correct F a.B₁ a.K Λ (dyadic c₂ n) P l))

def Plan.unreliable (Λ c₂ : ℝ) (P : Population ℓ) (l : ℝ) : Set (View ℓ n p a.k a.B₂) :=
  {y | ¬ correct F a.B₁ a.K Λ (dyadic c₂ n) P l y.1.1
    (pick F a.B₁ a.B₂ a.K Λ (dyadic c₂ n) a.t y)}

def Plan.regular (n : ℕ) (b Λ B : ℝ) := ∀ p, Probe.Side n p b →
    ∀ (P : Population ℓ) (l : ℝ), P ∈ F.atLevel l → 1 ≤ l → l ≤ Λ →
      IsProbabilityMeasure (Path.Basis.walkLaw (n := n) P (CandidateNet.fit F)) ∧
      ∃ G : Set (Base ℓ n p a.k a.B₂), MeasurableSet G ∧
        baseLaw F P n p a.k a.B₂ Gᶜ ≤ ENNReal.ofReal (a.K/(n:ℝ)^3) ∧
        ∀ d ∈ G, Ready F a.B₁ a.B₂ Λ P l B a.K d

theorem Plan.finite_bound (ht : GoodTrial B a.t C c r₀ R) (hΛ : 1 ≤ Λ)
    (hn : 4*F.R^2/F.δ ≤ n) (hg : a.regular n b Λ B)
    (hr : Rate ℓ C c c₂ (max a.K Λ) R (min r₀ (1/100)) n)
    (hs : Probe.Side n p b) (hP : P ∈ F.atLevel l) (hl : c₂*rho n ≤ l-1) (hu : l ≤ Λ) :
    IsProbabilityMeasure (a.sample P n p) ∧
    a.sample P n p {w | ¬ a.Verified Λ c₂ P l w} ≤
      ENNReal.ofReal ((a.K+1+ℓ)/(n:ℝ)^2) := by
  have hl' : 1+1.01*dyadic c₂ n ≤ l := by linarith [hr.pos,hr.upper]
  have hl₀ : 1 ≤ l := by linarith [hr.pos]
  have hbox := F.box _ hP.1
  have := GraphSample.original_prob P p F.positive hbox hn
  have := GraphSample.graph_prob P 1 n p
  refine ⟨by unfold Plan.sample; infer_instance,?_⟩
  obtain ⟨hp,G,hG,hG',hready⟩ := hg p hs P l hP hl₀ hu
  have he : MeasurableSet (a.unreliable (n:=n) (p:=p) Λ c₂ P l) :=
    (measurable_event F a.B₁ a.B₂ a.K Λ (dyadic c₂ n) a.t
      (correct F a.B₁ a.K Λ (dyadic c₂ n) P l)).compl
  refine le_trans (transfer F F.positive hbox hn he hG hG' ?_) (risk_rate a.cap hr.hn)
  intro d hd
  have hv := hready d hd
  have hscale : a.K * Path.scale n ≤ dyadic c₂ n :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Replicate.scale_pos hr.hn).le).trans hr.scale
  have hmesh : 100*Λ ≤ n*dyadic c₂ n :=
    (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)).trans hr.mesh
  refine le_trans (measure_mono ?_) ((all_slots hv ht hΛ hl₀ hr.pos
    (hr.small.trans (min_le_right _ _)) hscale (hr.small.trans (min_le_left _ _))
    hr.lower hr.fourth).trans hr.union)
  intro z hz hall
  exact hz (earliest hv hΛ a.cap hr.hn hr.pos hscale hmesh hl' hu hall)

structure Plan.Valid (Λ c₂ b : ℝ) (n : ℕ) : Prop where
  bits : Path.Color.BitProgram n (Path.Basis.walkCutoff n a.B₂) a.k a.j
  hn : 0 < n
  positive : 0 < dyadic c₂ n
  small : dyadic c₂ n ≤ 1/100
  upper : dyadic c₂ n ≤ c₂*rho n / 2
  noise : CandidateNet.noise n ≤ √(rho n)
  bound : ∀ p, Probe.Side n p b → ∀ (P : Population ℓ) (l : ℝ), P ∈ F.atLevel l →
    c₂*rho n ≤ l-1 → l ≤ Λ →
    IsProbabilityMeasure (a.sample P n p) ∧
      a.sample P n p {w | ¬ a.Verified Λ c₂ P l w} ≤ ENNReal.ofReal ((a.K+1+ℓ)/(n:ℝ)^2)

theorem plan_exists (F : Classes ℓ) (hb : 1 ≤ b) (hΛ : 1 ≤ Λ) :
    ∃ a : Plan F, ∀ᶠ c₂ : ℝ in atTop, 1 ≤ c₂ ∧ ∀ᶠ n : ℕ in atTop, a.Valid Λ c₂ b n := by
  obtain ⟨B₁,hB₁,h₁⟩ := exists_between F.limit_lt
  obtain ⟨B₂,hB₂,h₂⟩ := exists_between h₁
  obtain ⟨S⟩ := CandidateNet.setup F hB₁ h₁
  obtain ⟨k,j,B,K,hB,hK,hg⟩ := graph_ready S hB₂ h₂ hb hΛ
  obtain ⟨t,c,r₀,R,hc,hr₀,ht⟩ := noisy_trial hB
  let a : Plan F := ⟨B₁,B₂,K,t,k,j,S,hB₂,h₂,hK,ht.2.2.1⟩
  refine ⟨a,?_⟩
  filter_upwards [rates ℓ (by norm_num : (0:ℝ) < 20) hc] with c₂ hr
  refine ⟨hr.1,?_⟩
  filter_upwards [hg,hr.2 (max K Λ) R (lt_min hr₀ (by norm_num : (0:ℝ) < 1/100)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (4*F.R^2/F.δ))]
    with n hg' h hn
  exact ⟨hg'.1,h.hn,h.pos,h.small.trans (min_le_right _ _),h.upper,h.sqrt,
    fun _ hp _ _ hP hl hu => a.finite_bound ht hΛ hn hg'.2 h hp hP hl hu⟩

end GraphClustering.TrialSearch
end
