module

public import Intervals
public import Shells
public import Innermost

/-!
The lower bound in Appendix D. A single prior is used for all sample sizes
and tolerances. At each n the measurable observation space can change.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology
namespace GraphClustering
noncomputable section

variable {Θ : Type*} [MeasurableSpace Θ]

section Fixed
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Estimators see only o. Independent randomization can be included in o. -/
def bestSuccess (π : Measure Θ) (Q : Measure Ω) (c : Θ → ℝ) (ε : ℝ)
    (P : Θ × Ω → ℝ) : ℝ :=
  ⨆ u : {u : Ω → ℝ // Measurable u}, success π Q c ε P u.val univ

/-- L is the restricted density. D bounds the mass removed and M the sum
of the second moments. All these choices precede the choice of estimator. -/
def hasRestriction (π : Measure Θ) (Q : Measure Ω) (c : Θ → ℝ) (B ε : ℝ)
    (P : Θ × Ω → ℝ) (D M : ℝ) : Prop :=
  ∃ L : Θ × Ω → ℝ, Integrable L (π.prod Q) ∧ (∀ z, 0 ≤ L z) ∧
    (∀ᵐ z ∂π.prod Q, L z ≤ P z) ∧ (∫ z, P z - L z ∂π.prod Q) ≤ D ∧
    (∀ i ∈ bins B ε, Integrable (fun o => binDensity π c ε L i o ^ 2) Q) ∧
    energy π Q c B ε L ≤ M

theorem bestSuccess_le {π : Measure Θ} {Q : Measure Ω}
    [IsProbabilityMeasure π] [IsProbabilityMeasure Q]
    {c : Θ → ℝ} (hc : Measurable c) {B ε : ℝ} (hb : ∀ θ, |c θ| ≤ B) (he : 0 < ε)
    {P : Θ × Ω → ℝ} (hp : Integrable P (π.prod Q))
    {D M : ℝ} (h : hasRestriction π Q c B ε P D M) :
    bestSuccess π Q c ε P ≤ D + Real.sqrt (3 * M) := by
  obtain ⟨L, hl, hn, hdom, hd, h₂, hm⟩ := h
  have : Nonempty {u : Ω → ℝ // Measurable u} := ⟨⟨fun _ => 0, measurable_const⟩⟩
  apply ciSup_le
  rintro ⟨u, hu⟩
  let E := {z : Θ × Ω | z.2 ∈ (univ : Set Ω) ∧ |u z.2 - c z.1| ≤ ε}
  have hE : MeasurableSet E := (measurable_snd MeasurableSet.univ).inter
    (measurableSet_le (continuous_abs.measurable.comp
      ((hu.comp measurable_snd).sub (hc.comp measurable_fst))) measurable_const)
  have hmass : success π Q c ε P u univ ≤
      (∫ z, P z - L z ∂π.prod Q) + success π Q c ε L u univ := by
    unfold success
    have hdif : Integrable (fun z => P z - L z) (π.prod Q) := hp.sub hl
    rw [← integral_add hdif (hl.indicator hE)]
    apply integral_mono_ae (hp.indicator hE) (hdif.add (hl.indicator hE))
    filter_upwards [hdom] with z hz
    change E.indicator P z ≤ P z - L z + E.indicator L z
    by_cases hmem : z ∈ E
    · simp only [indicator_of_mem hmem, sub_add_cancel, le_refl]
    · simp only [indicator_of_notMem hmem, add_zero, sub_nonneg.mpr hz]
  refine hmass.trans (add_le_add hd ?_)
  apply (interval_bound hc hb he hl hn h₂ hu MeasurableSet.univ).trans
  apply Real.sqrt_le_sqrt
  rw [probReal_univ, mul_one]
  exact mul_le_mul_of_nonneg_left hm (by norm_num)

end Fixed

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]

/-- The conclusion of Theorem 2(ii) given the restricted moment estimates
of Lemma 9. The tolerance sequence is arbitrary and the prior π is fixed. -/
theorem necessity_of_restricted_moments {π : Measure Θ} [IsProbabilityMeasure π]
    {Q : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (Q n)]
    {c : Θ → ℝ} (hc : Measurable c) {B : ℝ} (hb : ∀ θ, |c θ| ≤ B)
    {ε : ℕ → ℝ} (he : ∀ n, 0 < ε n)
    {P : ∀ n, Θ × Ω n → ℝ} (hp : ∀ n, Integrable (P n) (π.prod (Q n)))
    (hn : ∀ n z, 0 ≤ P n z)
    (h : ∀ ξ : ℝ, 0 < ξ → ξ < 1 → ∃ D M : ℕ → ℝ,
      Tendsto D atTop (𝓝 (2 * ξ)) ∧ Tendsto M atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, hasRestriction π (Q n) c B (ε n) (P n) (D n) (M n)) :
    Tendsto (fun n => bestSuccess π (Q n) c (ε n) (P n)) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards with n
    apply ha.trans_le
    exact Real.iSup_nonneg fun _ => integral_nonneg (indicator_nonneg fun z _ => hn n z)
  · intro b hbpos
    let ξ := min (b / 4) (1 / 2)
    have hξ : 0 < ξ := lt_min (by linarith) (by norm_num)
    have hsmall : 2 * ξ < b := by
      linarith only [hbpos, show ξ ≤ b / 4 from min_le_left _ _]
    obtain ⟨D, M, hD, hM, hrest⟩ := h ξ hξ ((min_le_right _ _).trans_lt (by norm_num))
    have ht := hD.add (hM.const_mul 3).sqrt
    rw [mul_zero, Real.sqrt_zero, add_zero] at ht
    filter_upwards [hrest, ht.eventually (gt_mem_nhds hsmall)] with n hres hlt
    exact (bestSuccess_le hc hb (he n) (hp n) hres).trans_lt hlt

end
end GraphClustering
