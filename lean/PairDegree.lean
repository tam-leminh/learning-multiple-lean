module

public import DegreeResult

/-! Appendix E, Proposition 3, Case 1. When the two degree parameters
differ, a single measurable rule using only the degree histogram separates
the laws. The rule also works for any two allowed graph interactions. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section

open Filter Topology

namespace GraphClustering.Degree

variable {ℓ : ℕ} {δ R : ℝ} {η θ : Param ℓ}

/-- The decision is true for the first law, including an exact tie. -/
def nearerFirst (η θ ξ : Param ℓ) : Bool :=
  if paramDistance ξ η ≤ paramDistance ξ θ then true else false

theorem nearerFirst_measurable (η θ : Param ℓ) : Measurable (nearerFirst η θ) := by
  have h (μ : Param ℓ) : Continuous (fun ξ => paramDistance ξ μ) := by
    unfold paramDistance
    fun_prop
  exact Measurable.ite (measurableSet_le (h η).measurable (h θ).measurable)
    measurable_const measurable_const

/-- An incorrect decision forces an estimation error of at least half
the fixed maximum-norm separation, even though the decision itself
uses Euclidean distances. -/
theorem nearerFirst_error (η θ ξ : Param ℓ) :
    (nearerFirst η θ ξ = false → dist η θ ≤ 2 * paramDistance ξ η) ∧
    (nearerFirst η θ ξ = true → dist η θ ≤ 2 * paramDistance ξ θ) := by
  have h : dist η θ ≤ paramDistance ξ η + paramDistance ξ θ := by
    apply (dist_triangle η ξ θ).trans
    rw [dist_comm η ξ]
    exact add_le_add (paramDistance_bounds ξ η).1 (paramDistance_bounds ξ θ).1
  unfold nearerFirst
  split <;> constructor <;> intro hsel <;> first | contradiction | linarith

private theorem degree_test_error {μ : Param ℓ} {τ C : ℝ}
    (hδ : 0 < δ) (hμ : InBox δ R μ) (hτ : |τ| ≤ 1) (hne : η ≠ θ)
    (fit : ℕ → (Fin (2 * ℓ) → ℝ) → Param ℓ)
    (hfit : ∀ᶠ n : ℕ in atTop,
      graphAvg (n := n) μ τ (fun g =>
        if C * Real.sqrt (Real.log n / n) < paramDistance (fit n (histogram ℓ g)) μ
        then 1 else 0) ≤ C * (n : ℝ) ^ (-(1 : ℝ)))
    (wrong : Bool) (herr : ∀ ξ, nearerFirst η θ ξ = wrong → dist η θ ≤ 2 * paramDistance ξ μ) :
    Tendsto (fun n : ℕ => graphAvg (n := n) μ τ (fun g =>
      if nearerFirst η θ (fit n (histogram ℓ g)) = wrong then 1 else 0)) atTop (𝓝 0) := by
  have hlog : Tendsto (fun n : ℕ => Real.log n / n) atTop (𝓝 (0:ℝ)) := by
    simpa only [Function.comp_def, pow_one, one_mul, add_zero] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  have hs := hlog.sqrt.const_mul C
  rw [Real.sqrt_zero, mul_zero] at hs
  have hsmall := hs.eventually (gt_mem_nhds (half_pos (dist_pos.mpr hne)))
  have hl : Tendsto (fun n : ℕ => C * (n : ℝ) ^ (-(1 : ℝ))) atTop (𝓝 0) := by
    simpa only [Real.rpow_neg_one, Function.comp_def, mul_zero] using
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul C
  have hn := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (2*R^2/δ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl ?_ ?_
  · filter_upwards [hn] with n hn'
    have hz : graphAvg (n := n) μ τ (fun _ => 0) = 0 := by simp [graphAvg, edgeAvg]
    apply hz.ge.trans
    apply graph_mono hδ hμ hτ hn'
    intro g
    split <;> simp
  · filter_upwards [hn, hsmall, hfit] with n hn' hs' hf
    apply le_trans _ hf
    apply graph_mono hδ hμ hτ hn'
    intro g
    split_ifs with hw hlarge
    · exact le_rfl
    · have hd := herr _ hw
      change C * Real.sqrt (Real.log n / n) < dist η θ / 2 at hs'
      linarith only [hd, hs', hlarge]
    · exact zero_le_one
    · exact le_rfl

/-- Proposition 3 for distinct degree parameters. The same degree-only
test works for both choices of interaction, without observing either one.
The two indicators are the errors under the first and second law. -/
theorem pair_degree_test [NeZero ℓ] (hδ : 0 < δ) (hη : InBox δ R η)
    (hθ : InBox δ R θ) (hne : η ≠ θ) :
    ∃ test : ℕ → (Fin (2 * ℓ) → ℝ) → Bool,
      (∀ n, 0 < n → Measurable (test n)) ∧
      ∀ τ τ' : ℝ, |τ| ≤ 1 → |τ'| ≤ 1 →
      Tendsto (fun n : ℕ => graphAvg (n := n) η τ (fun g =>
        if test n (histogram ℓ g) = false then 1 else 0)) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => graphAvg (n := n) θ τ' (fun g =>
        if test n (histogram ℓ g) = true then 1 else 0)) atTop (𝓝 0) := by
  let S := {μ : Param ℓ | InBox δ R μ}
  have hR := (hη.rate 0).trans (hη.rate_le 0)
  obtain ⟨_,fit,_,hgrid,hfit⟩ := degree_fit (S := S) hδ hR ⟨η, hη⟩ (fun _ h => h)
  obtain ⟨C,_,htail⟩ := hfit 1 zero_lt_one
  refine ⟨fun n z => nearerFirst η θ (fit n z), fun n hn =>
    (nearerFirst_measurable η θ).comp (hgrid n hn).1, ?_⟩
  intro τ τ' hτ hτ'
  exact ⟨degree_test_error (C := C) hδ hη hτ hne fit
      (htail.mono fun _ h => h η τ hη hτ) false (fun ξ => (nearerFirst_error η θ ξ).1),
    degree_test_error (C := C) hδ hθ hτ' hne fit
      (htail.mono fun _ h => h θ τ' hθ hτ') true (fun ξ => (nearerFirst_error η θ ξ).2)⟩

end GraphClustering.Degree
end
