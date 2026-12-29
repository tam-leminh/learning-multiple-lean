module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
The moment bounds used in Appendix R, Lean Lemma 24. The discriminant argument
for the covariance does not divide by the variance, so it covers point masses.
-/

@[expose] public section

open MeasureTheory

namespace GraphClustering

variable {μ : Measure ℝ}

private theorem add_int {f g : ℝ → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun x => f x + g x) μ := hf.add hg

variable [IsProbabilityMeasure μ]

private theorem moment_integrable (h : ∀ᵐ x ∂μ, x ∈ Set.Icc (0 : ℝ) (Real.sqrt 2)) (k : ℕ) :
    Integrable (fun x : ℝ => x ^ k) μ := by
  apply (integrable_const ((Real.sqrt 2) ^ k)).mono' (by fun_prop)
  filter_upwards [h] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hx.1 k)]
  exact pow_le_pow_left₀ hx.1 hx.2 k

/-- The bounds on the first four moments of a loading on [0,√2]. -/
theorem loading_moments (h : ∀ᵐ x ∂μ, x ∈ Set.Icc (0 : ℝ) (Real.sqrt 2)) :
    let r := ∫ x, x ∂μ
    let q := ∫ x, x ^ 2 ∂μ
    let m := ∫ x, x ^ 3 ∂μ
    let n := ∫ x, x ^ 4 ∂μ
    0 ≤ r ∧ r ≤ Real.sqrt 2 ∧ 0 ≤ q ∧ q ≤ 2 ∧ q ≤ Real.sqrt 2 * r ∧
    r ^ 2 ≤ q ∧ m ≤ 2 * r ∧ q ^ 2 ≤ n ∧ n ≤ 2 * q ∧
    (m - r * q) ^ 2 ≤ (q - r ^ 2) * q * (2 - q) := by
  intro r q m n
  have h₁ : Integrable (fun x : ℝ => x) μ := by
    simpa only [pow_one] using moment_integrable h 1
  have h₂ := moment_integrable h 2
  have h₃ := moment_integrable h 3
  have h₄ := moment_integrable h 4
  have hs : ∀ᵐ x ∂μ, x ^ 2 ≤ 2 := by
    filter_upwards [h] with x hx
    exact (pow_le_pow_left₀ hx.1 hx.2 2).trans_eq (Real.sq_sqrt (by norm_num))
  have hr : 0 ≤ r := integral_nonneg_of_ae (h.mono fun _ hx => hx.1)
  have hr' : r ≤ Real.sqrt 2 := by
    simpa [r] using integral_mono_ae h₁ (integrable_const (Real.sqrt 2)) (h.mono fun _ hx => hx.2)
  have hq : 0 ≤ q := integral_nonneg fun x => sq_nonneg x
  have hq' : q ≤ 2 := by
    simpa [q] using integral_mono_ae h₂ (integrable_const (2 : ℝ)) hs
  have hqr : q ≤ Real.sqrt 2 * r := by
    unfold r
    rw [← integral_const_mul]
    apply integral_mono_ae h₂ (h₁.const_mul _)
    filter_upwards [h] with x hx
    rw [sq]
    exact mul_le_mul_of_nonneg_right hx.2 hx.1
  have hvar : r ^ 2 ≤ q := by
    have hp : 0 ≤ ∫ x, x ^ 2 + (-2 * r) * x + r ^ 2 ∂μ :=
      integral_nonneg fun x => by
        simp only [Pi.zero_apply]
        linarith only [sq_nonneg (x - r)]
    rw [integral_add (add_int h₂ (h₁.const_mul _)) (integrable_const _),
      integral_add h₂ (h₁.const_mul _), integral_const_mul, integral_const] at hp
    simp only [probReal_univ, one_smul] at hp
    change 0 ≤ q + -2 * r * r + r ^ 2 at hp
    linarith
  have hm : m ≤ 2 * r := by
    unfold r
    rw [← integral_const_mul]
    apply integral_mono_ae h₃ (h₁.const_mul _)
    filter_upwards [h, hs] with x hx hsx
    exact (pow_succ x 2).trans_le (mul_le_mul_of_nonneg_right hsx hx.1)
  have hn : n ≤ 2 * q := by
    unfold q
    rw [← integral_const_mul]
    apply integral_mono_ae h₄ (h₂.const_mul _)
    filter_upwards [hs] with x hsx
    exact (pow_add x 2 2).trans_le (mul_le_mul_of_nonneg_right hsx (sq_nonneg x))
  -- Integrate the square of (x² - q) + t (x - r).
  have hquad : ∀ t : ℝ,
      0 ≤ (q - r ^ 2) * (t * t) + (2 * (m - r * q)) * t + (n - q ^ 2) := by
    intro t
    let c := q + t * r
    have hp : 0 ≤ ∫ x, x ^ 4 + (2 * t) * x ^ 3 + (t ^ 2 - 2 * c) * x ^ 2 +
        (-2 * t * c) * x + c ^ 2 ∂μ := by
      apply integral_nonneg
      intro x
      simp only [Pi.zero_apply]
      linarith only [sq_nonneg (x ^ 2 + t * x - c)]
    have hi := add_int h₄ (h₃.const_mul (2 * t))
    have hj := add_int hi (h₂.const_mul (t ^ 2 - 2 * c))
    rw [integral_add (add_int hj (h₁.const_mul _)) (integrable_const _),
        integral_add hj (h₁.const_mul _), integral_add hi (h₂.const_mul _),
        integral_add h₄ (h₃.const_mul _), integral_const_mul, integral_const_mul,
        integral_const_mul, integral_const] at hp
    simp only [probReal_univ, one_smul] at hp
    change 0 ≤ n + 2 * t * m + (t ^ 2 - 2 * c) * q + -2 * t * c * r + c ^ 2 at hp
    unfold c at hp
    linarith only [hp]
  have hvar₂ : q ^ 2 ≤ n := by linarith only [hquad 0]
  refine ⟨hr, hr', hq, hq', hqr, hvar, hm, hvar₂, hn, ?_⟩
  have hd := discrim_le_zero hquad
  unfold discrim at hd
  linarith only [hd, mul_le_mul_of_nonneg_left hn (sub_nonneg.mpr hvar)]

end GraphClustering
