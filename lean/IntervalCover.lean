module

public import IntervalProduct

/-! Outer measure bounds for individual shells and arbitrary finite covers by profile balls and strips. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Replicate
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Interval

variable {Θ Ω ι : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω]
variable {μ : Measure Θ} {Q : Measure Ω} {c : Θ → ℝ} {ε : ℝ} {B : IntervalPartition ι ε}
variable {m n J d j : ℕ} {T V u : ℝ} {gap : Θ → Θ → ℝ} {x : Θ}


/-- The balls and strips need no measurability assumption. Use a measurable
superset of equal outer measure for each term of the finite cover. -/
theorem cover {ν : Measure Θ} {f : Θ → ℝ≥0∞} {s : Finset ℕ}
    {E : ℕ → Set Θ} {R U : ℕ → ℝ}
    (h : ∀ᵐ y ∂ν, ∃ j ∈ s, y ∈ E j ∧ f y ≤ ENNReal.ofReal (R j))
    (hR : ∀ j ∈ s, 0 ≤ R j) (hU : ∀ j ∈ s, 0 ≤ U j)
    (hu : ∀ j ∈ s, ν (E j) ≤ ENNReal.ofReal (U j)) :
    (∫⁻ y, f y ∂ν) ≤ ENNReal.ofReal (∑ j ∈ s, R j * U j) := by
  let a := fun j => (toMeasurable ν (E j)).indicator (fun _ => ENNReal.ofReal (R j))
  have ha (j : ℕ) : Measurable (a j) :=
    measurable_const.indicator (measurableSet_toMeasurable _ _)
  refine le_trans (b := ∫⁻ y, ∑ j ∈ s, a j y ∂ν) (lintegral_mono_ae ?_) ?_
  · filter_upwards [h] with y hy
    obtain ⟨j,hj,he,hf⟩ := hy
    refine le_trans ?_ (single_le_sum (f := fun j => a j y) (fun _ _ => bot_le) hj)
    simpa only [a,Set.indicator_of_mem (subset_toMeasurable ν (E j) he)] using hf
  rw [lintegral_finsetSum s (fun j _ => ha j),
    ENNReal.ofReal_sum_of_nonneg (fun j hj => mul_nonneg (hR j hj) (hU j hj))]
  refine sum_le_sum fun j hj => ?_
  unfold a
  rw [lintegral_indicator (measurableSet_toMeasurable _ _),setLIntegral_const,
    measure_toMeasurable,ENNReal.ofReal_mul (hR j hj)]
  exact mul_le_mul_right (hu j hj) _

def strip (c : Θ → ℝ) (x : Θ) (ε : ℝ) := {y | |c y - c x| ≤ ε}

def sector (gap : Θ → Θ → ℝ) (c : Θ → ℝ) (x : Θ) (ε : ℝ) (j : ℕ) :=
  {y | (j = 0 ∨ gap x y ≤ spacing j) ∧ |c y - c x| ≤ ε}

def amount (V : ℝ) (d : ℕ) (ε : ℝ) (j : ℕ) :=
  V * spacing j ^ d * min 1 (ε / spacing j)

structure Prior (μ : Measure Θ) (c : Θ → ℝ) (gap : Θ → Θ → ℝ) (d : ℕ) (V : ℝ) : Prop where
  positive : 0 < V
  target : Measurable c
  outer : ∀ᵐ x ∂μ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 → μ.real (strip c x ε) ≤ V * ε
  local_mass : ∀ᵐ x ∂μ, ∀ r ε : ℝ, 0 < r → r ≤ 1 → 0 < ε → ε ≤ 1 →
    μ.real {y | gap x y ≤ r ∧ |c y - c x| ≤ ε} ≤ V * r ^ d * min 1 (ε/r)

theorem amount_zero (V : ℝ) (d : ℕ) (h : ε ≤ 1) : amount V d ε 0 = V*ε := by
  simp [amount,spacing,min_eq_right h]

theorem amount_pos (hV : 0 < V) (d : ℕ) (he : 0 < ε) (j : ℕ) :
    0 < amount V d ε j := by
  have := spacing_pos j
  unfold amount
  positivity

theorem Prior.mass [IsProbabilityMeasure μ] (h : Prior μ c gap d V) (he : 0 < ε) (he' : ε ≤ 1) :
    ∀ᵐ x ∂μ, ∀ j, μ (sector gap c x ε j) ≤ ENNReal.ofReal (amount V d ε j) := by
  filter_upwards [h.outer,h.local_mass] with x h1 h2
  intro j
  have hh : μ.real (sector gap c x ε j) ≤ amount V d ε j := by
    by_cases hj : j = 0
    · subst j
      simpa only [sector,true_or,true_and,amount_zero _ _ he',strip] using h1 ε he he'
    simpa only [sector,hj,false_or,amount] using h2 (spacing j) ε (spacing_pos j) (spacing_le j) he he'
  have hh' := ENNReal.ofReal_le_ofReal hh
  rwa [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at hh'

theorem integrated [IsProbabilityMeasure μ] (h : Prior μ c gap d V)
    {L : Θ → Ω → ℝ≥0∞} {D : ι → Ω → ℝ≥0∞} (hD : Dominated μ Q c B L D)
    (hm : ∀ᵐ x ∂μ, Measurable (L x)) (he : 0 < ε) (he' : ε ≤ 1)
    {s : Finset ℕ} {R : ℕ → ℝ} (hR : ∀ j ∈ s, 0 ≤ R j)
    (hL : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, ∃ j ∈ s, (j = 0 ∨ gap x y ≤ spacing j) ∧
      product Q L x y ≤ ENNReal.ofReal (R j)) :
    total Q D ≤ ENNReal.ofReal (∑ j ∈ s, R j * amount V d ε j) := by
  refine sum_bound (μ := μ) (B := B) h.target fun i => (hD.square hm i).trans ?_
  rw [← setLIntegral_const]
  refine lintegral_mono_ae ?_
  have hi := measurable_bin h.target B i
  filter_upwards [ae_restrict_mem hi,ae_restrict_of_ae hL,ae_restrict_of_ae (h.mass he he')]
    with x hx hxy hv
  refine cover (E := sector gap c x ε) ?_ hR
    (fun j _ => (amount_pos h.positive d he j).le)
    (fun j _ => (Measure.restrict_apply_le _ _).trans (hv j))
  filter_upwards [ae_restrict_mem hi,ae_restrict_of_ae hxy] with y hy hxy
  obtain ⟨j,hj,hg,hu⟩ := hxy
  exact ⟨j,hj,⟨hg,bin_close hx hy⟩,hu⟩

end GraphClustering.Interval
end
