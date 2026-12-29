module

public import Proposition1First

/-! The original population hypotheses and the ordinary expectation for a measurable decision rule. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory GraphClustering.Degree GraphClustering.LocalLaw
open scoped Topology ENNReal RealInnerProductSpace Classical
open ProbabilityTheory GraphClustering.PairTest GraphClustering.Reference GraphClustering.Probe
open GraphClustering.Angular GraphClustering.Likelihood GraphClustering.PairCount
namespace GraphClustering.Recovery

variable {n p ℓ : ℕ} {δ T K H b y ε : ℝ} {P : Population ℓ}
variable {w v : E p} {g : Graph n} {a : Aux n ℓ} {x j : Draw n ℓ} {z t : Loads n}
variable {U : Set (Vertex n ℓ)}


open GraphClustering.LoadingPath (oneRead measurable_oneRead)

theorem payoff_meas (P : Population ℓ) (A : Estimator n p) :
    Measurable (payoff P A) := by
  have hm : Measurable (fun r : Spins n × LoadingPath.Obs n p => reward A r.1 r.2) :=
    measurable_from_prod_countable_right (reward_meas A)
  have hs : Measurable (fun v : (E p × Vertex n ℓ) × Data n p => marks v.1.2.1.1) :=
    (measurable_of_countable marks).comp measurable_fst.snd.fst.fst
  exact (hm.comp (hs.prodMk (measurable_oneRead P))).lintegral_prod_right'

theorem reward_det {f : LoadingPath.Obs n p → Spins n} (hf : Measurable f) (s : Spins n)
    (r : LoadingPath.Obs n p) :
    reward (Kernel.deterministic f hf) s r = ENNReal.ofReal (overlap s (f r)) := by
  unfold reward
  rw [Kernel.deterministic_apply]
  simp_rw [mul_comm ((Measure.dirac (f r)) _)]
  rw [← lintegral_fintype]
  rw [lintegral_dirac]

private theorem real_iterated {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite ν] (f : X × Y → ℝ) (hf : Measurable f)
    (h : ∀ z, 0 ≤ f z) :
    (∫ z, f z ∂μ.prod ν) = (∫⁻ x, ∫⁻ y, ENNReal.ofReal (f (x,y)) ∂ν ∂μ).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall h) hf.aestronglyMeasurable,
    lintegral_prod _ hf.ennreal_ofReal.aemeasurable]

set_option maxHeartbeats 600000 in
theorem deterministic_mean (P : Population ℓ) {f : LoadingPath.Obs n p → Spins n}
    (hf : Measurable f) :
    meanOverlap P (Kernel.deterministic f hf) =
      ∫ v : (E p × Vertex n ℓ) × Data n p, overlap (marks v.1.2.1.1) (f (oneRead P v))
        ∂(drawLaw P n p).prod (stdGaussian (Data n p)) := by
  have hs : Measurable (fun v : (E p × Vertex n ℓ) × Data n p => marks v.1.2.1.1) :=
    (measurable_of_countable marks).comp measurable_fst.snd.fst.fst
  have hm : Measurable (fun v : (E p × Vertex n ℓ) × Data n p =>
      overlap (marks v.1.2.1.1) (f (oneRead P v))) :=
    (measurable_of_countable (Function.uncurry (overlap (n := n)))).comp
      (hs.prodMk (hf.comp (measurable_oneRead P)))
  exact (show meanOverlap P (Kernel.deterministic f hf) =
    (∫⁻ x : E p × Vertex n ℓ, ∫⁻ y : Data n p,
      ENNReal.ofReal (overlap (marks x.2.1.1) (f (oneRead P (x,y))))
      ∂stdGaussian (Data n p) ∂drawLaw P n p).toReal by
        simp only [meanOverlap,payoff,reward_det]).trans
    (real_iterated (drawLaw P n p) (stdGaussian (Data n p))
      (fun z => overlap (marks z.1.2.1.1) (f (oneRead P z))) hm
      (fun _ => overlap_nonneg _ _)).symm

variable {l u a₀ a₁ t₀ t₁ B₀ : ℝ}

/-- Proposition 1(i) under the primitive bounds on the degree, propensities,
interaction and graph level. The number of classes may vary without bound. -/
theorem proposition1_i_population
    (hl : 0 < l) (ha : 0 < a₀) (ht : 0 < t₀) (ht' : t₁ < 1)
    (hB : B₀ < 1) (hb : 1 ≤ b)
    (p ℓ : ℕ → ℕ) [∀ n, NeZero (ℓ n)] (P : ∀ n, Population (ℓ n))
    (A : ∀ n, Estimator n (p n)) [∀ n, IsMarkovKernel (A n)]
    (hp : ∀ᶠ n in atTop, Side n (p n) b)
    (h : ∀ᶠ n in atTop, l ≤ (P n).D ∧ (P n).D ≤ u ∧
      (∀ i, a₀ ≤ (P n).a i) ∧ (∀ i, (P n).a i ≤ a₁) ∧
      t₀ ≤ |(P n).τ| ∧ |(P n).τ| ≤ t₁ ∧ (P n).B ≤ B₀)
    (hlevel : ∀ α : ℝ, 0 < α → ∀ᶠ n in atTop, level (P n) ≤ 1 + α) :
    Tendsto (fun n => meanOverlap (P n) (A n)) atTop (𝓝 0) := by
  refine proposition1_i (margin_pos hl ha ht ht' hB zero_lt_one)
    (lt_of_lt_of_le zero_lt_one (le_max_left 1 (max u (u*a₁)))) hb p ℓ P A hp ?_ hlevel
  filter_upwards [h,hlevel 1 zero_lt_one] with n hx hs
  obtain ⟨hd,hu,ha₀,ha₁,hτ,hτ',hg⟩ := hx
  exact population_range hl ha ht ht' hB zero_lt_one hd hu ha₀ ha₁ hτ hτ' hg
    (by simpa only [one_add_one_eq_two] using hs)

end GraphClustering.Recovery
end
