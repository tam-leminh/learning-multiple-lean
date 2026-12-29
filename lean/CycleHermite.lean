module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.RingTheory.Polynomial.Hermite.Gaussian

/-!
Appendix P, Lean Lemma 22(i), Step 1. A shifted standard Gaussian has expected
Hermite polynomial equal to the corresponding power of the shift. For two
polynomials of the same entry, the recurrence also accounts for cross pairs.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Polynomial

namespace GraphClustering.Cycle

/-- The probabilists' Hermite polynomial evaluated at a real argument. -/
noncomputable def He (k : ℕ) (x : ℝ) : ℝ := aeval x (hermite k)

private theorem integrable_aeval (p : ℤ[X]) (m : ℝ) :
    Integrable (fun x : ℝ => aeval x p) (gaussianReal m 1) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [map_add, Pi.add_def] using hp.add hq
  | monomial k a =>
    have hpow : Integrable (fun x : ℝ => x ^ k) (gaussianReal m 1) :=
      integrable_pow_of_mem_interior_integrableExpSet (X := fun x : ℝ => x) (by simp) k
    simp only [aeval_monomial]
    exact hpow.const_mul _

private theorem integrable_aeval_shift (p : ℤ[X]) (m : ℝ) :
    Integrable (fun x : ℝ => aeval (x + m) p) (gaussianReal 0 1) := by
  have h : Integrable (fun x : ℝ => aeval x p) ((gaussianReal 0 1).map (· + m)) := by
    rw [gaussianReal_map_add_const, zero_add]
    exact integrable_aeval p m
  exact h.comp_measurable (by fun_prop)

theorem integrable_He_shift (k : ℕ) (m : ℝ) :
    Integrable (fun x : ℝ => He k (x + m)) (gaussianReal 0 1) :=
  integrable_aeval_shift (hermite k) m

private theorem integrable_pdf_mul {f : ℝ → ℝ} (hf : Integrable f (gaussianReal 0 1)) :
    Integrable (fun x => gaussianPDFReal 0 1 x * f x) := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero] at hf
  simpa only [toReal_gaussianPDF, smul_eq_mul] using
    (integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)).mp hf

private theorem pdf_deriv (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-x * gaussianPDFReal 0 1 x) x := by
  rw [gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one, sub_zero]
  have h := (((((hasDerivAt_id' x).pow 2).neg).div_const 2).exp).const_mul
    (Real.sqrt (2 * Real.pi))⁻¹
  convert h using 1
  simp only [Pi.neg_apply, Pi.pow_apply]
  ring

/- The derivative of the density times f is the density times g.
Both the product and its derivative are integrable, so both boundary terms vanish. -/
private theorem integral_gaussian_deriv_zero {f g : ℝ → ℝ}
    (hf : Integrable f (gaussianReal 0 1)) (hg : Integrable g (gaussianReal 0 1))
    (hd : ∀ x, HasDerivAt f (g x + x * f x) x) :
    (∫ x, g x ∂gaussianReal 0 1) = 0 := by
  have h : ∀ x, HasDerivAt (fun y => gaussianPDFReal 0 1 y * f y)
      (gaussianPDFReal 0 1 x * g x) x := by
    intro x
    convert (pdf_deriv x).mul (hd x) using 1
    ring
  have hf' := integrable_pdf_mul hf
  have hg' := integrable_pdf_mul hg
  have hbot := tendsto_zero_of_hasDerivAt_of_integrableOn_Iic (a := 0)
    (fun x _ => h x) hg'.integrableOn hf'.integrableOn
  have htop := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := 0)
    (fun x _ => h x) hg'.integrableOn hf'.integrableOn
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simpa only [sub_zero, smul_eq_mul] using integral_of_hasDerivAt_of_tendsto h hg' hbot htop

private theorem hasDerivAt_He_shift (k : ℕ) (m x : ℝ) :
    HasDerivAt (fun y => He k (y + m)) ((x + m) * He k (x + m) - He (k + 1) (x + m)) x := by
  have h := ((hermite k).hasDerivAt_aeval (x + m)).comp x ((hasDerivAt_id' x).add_const m)
  simpa only [He, hermite_succ, map_sub, map_mul, aeval_X, sub_sub_cancel, mul_one,
    Function.comp_def] using h

/-- For every real shift m, the Hermite correction of a single entry of degree
k has expectation m^k under standard Gaussian noise. -/
theorem integral_He_shift (k : ℕ) (m : ℝ) :
    (∫ x : ℝ, He k (x + m) ∂gaussianReal 0 1) = m ^ k := by
  induction k with
  | zero => simp [He]
  | succ k ih =>
    have h := integral_gaussian_deriv_zero (integrable_He_shift k m)
      (((integrable_He_shift k m).const_mul m).sub' (integrable_He_shift (k + 1) m))
      (fun x => by
        convert hasDerivAt_He_shift k m x using 1
        ring)
    rw [integral_sub ((integrable_He_shift k m).const_mul m)
      (integrable_He_shift (k + 1) m), integral_const_mul, ih, ← pow_succ', sub_eq_zero] at h
    exact h.symm

private theorem memLp_two_He_shift (k : ℕ) (m : ℝ) :
    MemLp (fun x : ℝ => He k (x + m)) 2 (gaussianReal 0 1) := by
  apply (memLp_two_iff_integrable_sq (integrable_He_shift k m).1).mpr
  simpa only [He, sq, map_mul] using integrable_aeval_shift (hermite k * hermite k) m

theorem integrable_He_mul_He_shift (k l : ℕ) (m t : ℝ) :
    Integrable (fun x : ℝ => He k (x + m) * He l (x + t)) (gaussianReal 0 1) := by
  simpa only [Pi.mul_def] using (memLp_two_He_shift k m).integrable_mul (memLp_two_He_shift l t)

private theorem hasDerivAt_He_shift_lower (l : ℕ) (t x : ℝ) :
    HasDerivAt (fun y => He l (y + t)) (l * He (l - 1) (x + t)) x := by
  have h := ((hermite l).hasDerivAt_aeval (x + t)).comp x ((hasDerivAt_id' x).add_const t)
  simpa only [He, derivative_hermite, map_mul, map_natCast, mul_one, Function.comp_def] using h

/-- An extra position in the first trace is either filled by its mean or
paired with one of the l positions in the other trace. The shifts may differ. -/
theorem integral_He_mul_He_shift_succ (k l : ℕ) (m t : ℝ) :
    (∫ x : ℝ, He (k + 1) (x + m) * He l (x + t) ∂gaussianReal 0 1) =
      m * (∫ x : ℝ, He k (x + m) * He l (x + t) ∂gaussianReal 0 1) +
      l * (∫ x : ℝ, He k (x + m) * He (l - 1) (x + t) ∂gaussianReal 0 1) := by
  have ha := (integrable_He_mul_He_shift k l m t).const_mul m
  have hb := (integrable_He_mul_He_shift k (l - 1) m t).const_mul (l : ℝ)
  have hc := integrable_He_mul_He_shift (k + 1) l m t
  have hab : Integrable (fun x => m * (He k (x + m) * He l (x + t)) +
      l * (He k (x + m) * He (l - 1) (x + t))) (gaussianReal 0 1) := by
    simpa only [Pi.add_def] using ha.add hb
  have h := integral_gaussian_deriv_zero (integrable_He_mul_He_shift k l m t) (hab.sub' hc)
    (fun x => by
      convert (hasDerivAt_He_shift k m x).mul (hasDerivAt_He_shift_lower l t x) using 1
      ring)
  rw [integral_sub hab hc, integral_add ha hb, integral_const_mul, integral_const_mul,
    sub_eq_zero] at h
  exact h.symm

/-- At zero shifts the only surviving choices pair every position. -/
theorem integral_He_mul_He (k l : ℕ) :
    (∫ x : ℝ, He k x * He l x ∂gaussianReal 0 1) = if k = l then (k.factorial : ℝ) else 0 := by
  have hz (x : ℝ) : He 0 x = 1 := by simp [He]
  induction k generalizing l with
  | zero =>
    cases l with
    | zero => simp [hz]
    | succ l => simpa [hz] using integral_He_shift (l + 1) 0
  | succ k ih =>
    cases l with
    | zero => simpa [hz] using integral_He_shift (k + 1) 0
    | succ l =>
      have h := integral_He_mul_He_shift_succ k (l + 1) 0 0
      simp only [add_zero, zero_mul, zero_add, Nat.add_sub_cancel] at h
      rw [h, ih]
      by_cases heq : k = l
      · subst l
        simp [Nat.factorial_succ]
      · simp [heq]

private noncomputable def pairsTerm (k l : ℕ) (m t : ℝ) (j : ℕ) : ℝ :=
  (k.choose j : ℝ) * (l.descFactorial j : ℝ) * m ^ (k - j) * t ^ (l - j)

private theorem pairsTerm_step (k l : ℕ) (m t : ℝ) (j : ℕ) :
    pairsTerm (k + 1) l m t (j + 1) =
      m * pairsTerm k l m t (j + 1) + l * pairsTerm k (l - 1) m t j := by
  have hfall : l.descFactorial (j + 1) = l * (l - 1).descFactorial j := by
    cases l with
    | zero => rw [Nat.zero_descFactorial_succ, zero_mul]
    | succ l => exact Nat.succ_descFactorial_succ l j
  unfold pairsTerm
  rw [Nat.choose_succ_succ', Nat.cast_add, hfall, Nat.cast_mul,
    show k + 1 - (j + 1) = k - j by omega, show l - (j + 1) = l - 1 - j by omega]
  by_cases hj : j < k
  · rw [show k - j = k - (j + 1) + 1 by omega, pow_succ]
    ring
  · rw [Nat.choose_eq_zero_of_lt (by omega : k < j + 1), Nat.cast_zero]
    ring

/-- The term for j pairs counts a choice of j slots in the first trace and
an injection of those slots into the second. Unpaired slots contribute their shifts. -/
theorem integral_He_mul_He_shift (k l : ℕ) (m t : ℝ) :
    (∫ x : ℝ, He k (x + m) * He l (x + t) ∂gaussianReal 0 1) =
      ∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ) * (l.descFactorial j : ℝ) * m ^ (k - j) * t ^ (l - j) := by
  change _ = ∑ j ∈ Finset.range (k + 1), pairsTerm k l m t j
  induction k generalizing l with
  | zero =>
    have hz (x : ℝ) : He 0 x = 1 := by simp [He]
    simp [hz, integral_He_shift, pairsTerm]
  | succ k ih =>
    have h0 : pairsTerm (k + 1) l m t 0 = m * pairsTerm k l m t 0 := by
      simp [pairsTerm, pow_succ]
      ring
    have hlast : pairsTerm k l m t (k + 1) = 0 := by simp [pairsTerm]
    have hs :
        (∑ j ∈ Finset.range (k + 1), pairsTerm k l m t (j + 1)) + pairsTerm k l m t 0 =
        ∑ j ∈ Finset.range (k + 1), pairsTerm k l m t j := by
      rw [← Finset.sum_range_succ', Finset.sum_range_succ _ (k + 1), hlast, add_zero]
    rw [integral_He_mul_He_shift_succ, ih, ih,
      Finset.sum_range_succ' (pairsTerm (k + 1) l m t), h0]
    simp_rw [pairsTerm_step]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← hs]
    ring

end GraphClustering.Cycle
