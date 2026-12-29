module

public import PressureOriginalPostBase

/-! Transfer the unnormalized pairing estimate through the feature tilt. -/

@[expose] public section
noncomputable section
open Finset Real MeasureTheory
open GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.PairTest
open GraphClustering.PairCount GraphClustering.PairCount.Original
open scoped Classical ENNReal
namespace GraphClustering.Pressure.Original

variable {n ℓ m : ℕ} {ρ b δ R : ℝ} {P : Population ℓ}
variable {d : Fin n → ℕ} {s : Fin n → Bool} {v : Fin n → ℝ}

/-- The interaction correction is independent of the integration field.
Pay it once, outside both the integral and the finite sum. -/
theorem fields_domination {a c h₀ τ σ b₀ r : ℝ} {H : Finset ℝ}
    {j : Fin n → Label ℓ} {t : Fin n → ℝ} (hr : 0 < ρ) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hp : pairAvg m d s j τ σ ≤
      a * √n * (∫ h in Set.Icc (-h₀) h₀, exp (G ρ m (tag d s j) h)) +
      c * ∑ h ∈ H, exp (G ρ m (tag d s j) h))
    (hclip : interactionSum v b s j t ≤ interactionSum v b₀ s j t + r) :
    ENNReal.ofReal (pairAvg m d s j τ σ * exp (interactionSum v b s j t)) ≤
      ENNReal.ofReal (exp r) * fields d s m ρ b₀ v h₀ a c H j t := by
  let f := fun h => exp (G ρ m (tag d s j) h)
  let U := Set.Icc (-h₀) h₀
  have hi : IntegrableOn f U := (Real.continuous_exp.comp
    (continuous_G hr m (tag d s j))).integrableOn_Icc
  have hf (x : ℝ) : 0 ≤ f x := (exp_pos _).le
  have hi' : 0 ≤ ∫ h in U, f h := integral_nonneg hf
  have hs : 0 ≤ ∑ h ∈ H, f h := sum_nonneg fun h _ => hf h
  have h₁ := mul_nonneg (mul_nonneg ha (Real.sqrt_nonneg (n:ℝ))) hi'
  have h₂ := mul_nonneg hc hs
  have hv := Real.exp_le_exp.mpr hclip
  rw [Real.exp_add] at hv
  refine (ENNReal.ofReal_le_ofReal (mul_le_mul hp hv (exp_pos _).le
    (add_nonneg h₁ h₂))).trans_eq ?_
  change ENNReal.ofReal ((a * √n * (∫ h in U, f h) + c * ∑ h ∈ H, f h) *
    (exp (interactionSum v b₀ s j t) * exp r)) =
    ENNReal.ofReal (exp r) * (ENNReal.ofReal a * (ENNReal.ofReal (√n) *
      (∫⁻ h in U, ENNReal.ofReal (f h * exp (interactionSum v b₀ s j t)))) +
    ENNReal.ofReal c * ∑ h ∈ H, ENNReal.ofReal (f h * exp (interactionSum v b₀ s j t)))
  simp_rw [ENNReal.ofReal_mul' (exp_pos (interactionSum v b₀ s j t)).le]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
    ← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hf),
    ← sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun h _ => hf h),
    ENNReal.ofReal_mul (add_nonneg h₁ h₂), ENNReal.ofReal_add h₁ h₂,
    ENNReal.ofReal_mul (mul_nonneg ha (Real.sqrt_nonneg _)), ENNReal.ofReal_mul ha,
    ENNReal.ofReal_mul hc, ENNReal.ofReal_mul (exp_pos _).le]
  ring

end GraphClustering.Pressure.Original
end
