module

public import MatrixSearchGeneralBound

/-! From an arcsine bound for all shrinking tolerances to a vanishing uniform error
probability at each fixed tolerance. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory GraphClustering.Cycle GraphClustering.SearchLimit
open scoped Classical ENNReal Topology
namespace GraphClustering.MatrixSearch.General

variable {T : ℕ → ℝ} {risk : ℕ → ℝ → ℝ≥0∞} {α : ℝ}
def arcRisk (α : ℝ) := ENNReal.ofReal ((2 / π) * arcsin √α)

theorem arcRisk_zero : Tendsto arcRisk (𝓝[>] 0) (𝓝 0) := by
  have h : Continuous arcRisk :=
    ENNReal.continuous_ofReal.comp
      (continuous_const.mul (Real.continuous_arcsin.comp Real.continuous_sqrt))
  simpa [arcRisk] using h.continuousWithinAt (x := 0) (s := Set.Ioi 0) |>.tendsto

theorem limsup_arc {f : ℕ → ℝ≥0∞} (h : ∀ δ : ℝ, 0 < δ →
    ∀ᶠ n in atTop, f n ≤ ENNReal.ofReal ((2 / π) * arcsin √α + δ)) :
    limsup f atTop ≤ arcRisk α := by
  have ht : Tendsto (fun n : ℕ => (2 / π) * arcsin √α + 1/((n:ℝ)+1))
      atTop (𝓝 ((2 / π) * arcsin √α)) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add ((2 / π) * arcsin √α)
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds (ENNReal.tendsto_ofReal ht)
    fun n => limsup_le_of_le (h := h _ (by positivity))

theorem uniform_consistency (hT : Tendsto T atTop atTop)
    (hm : ∀ n, Antitone (risk n))
    (h : ∀ α : ℝ, 0 < α → α < 1 →
      limsup (fun n => risk n (exp (-α * T n))) atTop ≤ arcRisk α)
    {t : ℝ} (ht : 0 < t) : Tendsto (fun n => risk n t) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · exact fun _ ha => (not_lt_of_ge bot_le ha).elim
  intro a ha
  obtain ⟨α, hα, hα', hsmall⟩ := (show ∀ᶠ α in 𝓝[>] (0 : ℝ),
      0 < α ∧ α < 1 ∧ arcRisk α < a by
    filter_upwards [self_mem_nhdsWithin,
      ((show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds).eventually_lt_const
        zero_lt_one),
      arcRisk_zero.eventually_lt_const ha] with α hp hu hs
    exact ⟨hp, hu, hs⟩).exists
  have he := Real.tendsto_exp_atBot.comp (hT.const_mul_atTop_of_neg (neg_lt_zero.mpr hα))
  filter_upwards [he.eventually_le_const ht,
    eventually_lt_of_limsup_lt ((h α hα hα').trans_lt hsmall)] with n hn hnear
  exact (hm n hn).trans_lt hnear

theorem cost_plus_arc {a : ℕ → ℝ≥0∞} (ha : Tendsto a atTop (𝓝 0))
    (α : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, a n + ENNReal.ofReal ((2/π) * arcsin √α + δ/2) ≤
      ENNReal.ofReal ((2/π) * arcsin √α + δ) := by
  have hnn : 0 ≤ (2/π) * arcsin √α :=
    mul_nonneg (by positivity) (Real.arcsin_nonneg.mpr (Real.sqrt_nonneg _))
  filter_upwards [ha.eventually_le_const (ENNReal.ofReal_pos.mpr (half_pos hδ))] with n hn
  refine (add_le_add_left hn _).trans_eq ?_
  rw [← ENNReal.ofReal_add (half_pos hδ).le (add_nonneg hnn (half_pos hδ).le)]
  congr 1
  ring

end GraphClustering.MatrixSearch.General
end
