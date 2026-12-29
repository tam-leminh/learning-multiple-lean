module

public import Necessity

/-!
Appendix J, Lean Lemma 15, before splitting the pairs by profile distance.
Both prior draws are restricted to one target interval without renormalizing.
Tonelli's theorem applies even before we have a finite second moment.
-/

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal
namespace GraphClustering
noncomputable section

variable {Θ Ω : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω]

def pairMass (π : Measure Θ) (Q : Measure Ω) (c : Θ → ℝ) (ε : ℝ)
    (L : Θ × Ω → ℝ) (i : ℤ) : ℝ≥0∞ :=
  let ν := π.restrict (cell c ε i)
  ∫⁻ p, ∫⁻ o, ENNReal.ofReal (L (p.1, o)) * ENNReal.ofReal (L (p.2, o)) ∂Q ∂ν.prod ν

variable {π : Measure Θ} {Q : Measure Ω}
    [IsProbabilityMeasure π] [IsProbabilityMeasure Q]

theorem pairMass_eq {L : Θ × Ω → ℝ} (hl : Integrable L (π.prod Q))
    (hmeas : Measurable L) (hn : ∀ z, 0 ≤ L z) (c : Θ → ℝ) (ε : ℝ) (i : ℤ) :
    pairMass π Q c ε L i = ∫⁻ o, ENNReal.ofReal (binDensity π c ε L i o ^ 2) ∂Q := by
  let ν := π.restrict (cell c ε i)
  let f (p : Θ × Θ) (o : Ω) :=
    ENNReal.ofReal (L (p.1, o)) * ENNReal.ofReal (L (p.2, o))
  have hm : Measurable (Function.uncurry f) := by
    exact (hmeas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).ennreal_ofReal.mul
      (hmeas.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).ennreal_ofReal
  change (∫⁻ p, ∫⁻ o, f p o ∂Q ∂ν.prod ν) = _
  rw [lintegral_lintegral_swap hm.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [hl.prod_left_ae] with o ho
  have ho' : Integrable (fun θ => L (θ, o)) ν := ho.integrableOn
  have hnn : 0 ≤ᵐ[ν] (fun θ => L (θ, o)) := Eventually.of_forall fun θ => hn (θ, o)
  have g : Measurable (fun θ => ENNReal.ofReal (L (θ, o))) :=
    (hmeas.comp (measurable_id.prodMk measurable_const)).ennreal_ofReal
  change (∫⁻ p, ENNReal.ofReal (L (p.1, o)) * ENNReal.ofReal (L (p.2, o)) ∂ν.prod ν) =
    ENNReal.ofReal ((∫ θ, L (θ, o) ∂ν) ^ 2)
  rw [lintegral_prod_mul g.aemeasurable g.aemeasurable,
    ENNReal.ofReal_pow (integral_nonneg_of_ae hnn),
    ofReal_integral_eq_lintegral_ofReal ho' hnn, sq]

/-- A finite bound on the sum of pair integrals supplies both the square
integrability and the moment bound needed for Lemma 8. -/
theorem restriction_of_pair_bound {P L : Θ × Ω → ℝ}
    (hl : Integrable L (π.prod Q)) (hmeas : Measurable L) (hn : ∀ z, 0 ≤ L z)
    (hdom : ∀ᵐ z ∂π.prod Q, L z ≤ P z) {D M : ℝ} (hM : 0 ≤ M)
    (hd : (∫ z, P z - L z ∂π.prod Q) ≤ D)
    {c : Θ → ℝ} {B ε : ℝ}
    (h : ∑ i ∈ bins B ε, pairMass π Q c ε L i ≤ ENNReal.ofReal M) :
    hasRestriction π Q c B ε P D M := by
  have hfin (i : ℤ) (hi : i ∈ bins B ε) : pairMass π Q c ε L i < ∞ :=
    lt_of_le_of_lt ((Finset.single_le_sum (f := pairMass π Q c ε L)
      (fun _ _ => bot_le) hi).trans h) ENNReal.ofReal_lt_top
  have hsq (i : ℤ) (hi : i ∈ bins B ε) :
      Integrable (fun o => binDensity π c ε L i o ^ 2) Q := by
    have he : Integrable L ((π.restrict (cell c ε i)).prod Q) :=
      hl.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
    have hb : Integrable (binDensity π c ε L i) Q := he.integral_prod_right
    constructor
    · simp only [sq]
      exact hb.aestronglyMeasurable.mul hb.aestronglyMeasurable
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _),
      ← pairMass_eq hl hmeas hn c ε i]
    exact hfin i hi
  refine ⟨L, hl, hn, hdom, hd, hsq, ?_⟩
  apply le_trans _ (ENNReal.toReal_le_of_le_ofReal hM h)
  rw [ENNReal.toReal_sum (fun i hi => (hfin i hi).ne)]
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro i hi
  rw [pairMass_eq hl hmeas hn, integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun _ => sq_nonneg _) (hsq i hi).aestronglyMeasurable]

end
end GraphClustering
