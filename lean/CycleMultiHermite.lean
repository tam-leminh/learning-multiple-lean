module

public import CycleHermite
public import Mathlib.MeasureTheory.Integral.Pi

/-! Appendix P. The one-coordinate recursion for all labelled traces at once.
After peeling a position from one trace, Gaussian integration by parts pairs
it with one of the remaining positions on a different trace. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Polynomial Finset
namespace GraphClustering.Cycle.Multi
noncomputable section

private theorem integrable_aeval (p : ℤ[X]) (m : ℝ) :
    Integrable (fun x : ℝ => aeval x p) (gaussianReal m 1) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [map_add, Pi.add_def] using hp.add hq
  | monomial k a =>
    have hpow : Integrable (fun x : ℝ => x ^ k) (gaussianReal m 1) :=
      integrable_pow_of_mem_interior_integrableExpSet (X := fun x : ℝ => x) (by simp) k
    simp only [aeval_monomial]
    exact hpow.const_mul _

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

variable {I : Type*} [Fintype I]

def heProduct (d : I → ℕ) (x : ℝ) : ℝ := ∏ i, He (d i) x

theorem integrable_heProduct (d : I → ℕ) :
    Integrable (heProduct d) (gaussianReal 0 1) := by
  unfold heProduct He
  simpa only [map_prod] using integrable_aeval (∏ i, hermite (d i)) 0

theorem deriv_he (k : ℕ) (x : ℝ) :
    HasDerivAt (He k) (x * He k x - He (k + 1) x) x := by
  unfold He
  simpa only [hermite_succ, map_sub, map_mul, aeval_X, sub_sub_cancel] using
    (hermite k).hasDerivAt_aeval x

private theorem deriv_he_lower (k : ℕ) (x : ℝ) :
    HasDerivAt (He k) ((k : ℝ) * He (k - 1) x) x := by
  unfold He
  simpa only [derivative_hermite, map_mul, map_natCast] using
    (hermite k).hasDerivAt_aeval x

variable [DecidableEq I]

def lower (d : I → ℕ) (i : I) : I → ℕ :=
  Function.update d i (d i - 1)

private theorem heProduct_lower (d : I → ℕ) (i : I) (x : ℝ) :
    heProduct (lower d i) x =
      He (d i - 1) x * ∏ j ∈ univ.erase i, He (d j) x := by
  rw [heProduct, ← mul_prod_erase _ _ (mem_univ i)]
  simp only [lower, Function.update_self]
  exact congrArg (_ * ·) (prod_congr rfl fun j hj => by rw [Function.update_of_ne
    (mem_erase.mp hj).1])

private theorem deriv_heProduct (d : I → ℕ) (i : I) (hi : 0 < d i) (x : ℝ) :
    HasDerivAt (heProduct (lower d i))
      (((∑ j ∈ univ.erase i, (d j : ℝ) * heProduct (lower (lower d i) j) x) -
        heProduct d x) + x * heProduct (lower d i) x) x := by
  let e := lower d i
  have h := HasDerivAt.fun_finsetProd (u := univ)
    (f := fun j => He (e j)) (f' := fun j => e j * He (e j - 1) x)
    (fun j _ => deriv_he_lower (e j) x)
  have he (j : I) :
      ((∏ t ∈ univ.erase j, He (e t) x) • ((e j : ℝ) * He (e j - 1) x)) =
      (e j : ℝ) * heProduct (lower e j) x := by
    rw [heProduct_lower, smul_eq_mul]
    ring
  simp only [he] at h
  rw [← add_sum_erase _ _ (mem_univ i)] at h
  have hj : (∑ j ∈ univ.erase i, (e j : ℝ) * heProduct (lower e j) x) =
      ∑ j ∈ univ.erase i, (d j : ℝ) * heProduct (lower e j) x := by
    exact sum_congr rfl fun j hj => by
      rw [show e j = d j from Function.update_of_ne (mem_erase.mp hj).1 _ _]
  have hi' : (e i : ℝ) * heProduct (lower e i) x =
      x * heProduct e x - heProduct d x := by
    have hw := (deriv_he_lower (e i) x).unique (deriv_he (e i) x)
    rw [show e i + 1 = d i by simp [e, lower, Nat.sub_add_cancel hi]] at hw
    rw [heProduct_lower, ← mul_assoc, hw, heProduct, heProduct,
      ← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase univ (fun j => He (d j) x) (mem_univ i)]
    have he' : (∏ j ∈ univ.erase i, He (e j) x) =
        ∏ j ∈ univ.erase i, He (d j) x :=
      prod_congr rfl fun j hj => by
        rw [show e j = d j from Function.update_of_ne (mem_erase.mp hj).1 _ _]
    rw [he']
    ring
  rw [hi', hj] at h
  convert! h using 1
  unfold e
  ring

/-- Pair one copy of this entry in trace i with a copy in a different trace. -/
theorem integral_heProduct_step (d : I → ℕ) (i : I) (hi : 0 < d i) :
    (∫ x, heProduct d x ∂gaussianReal 0 1) =
      ∑ j ∈ univ.erase i, (d j : ℝ) *
        ∫ x, heProduct (lower (lower d i) j) x ∂gaussianReal 0 1 := by
  have hj (j : I) := (integrable_heProduct (lower (lower d i) j)).const_mul (d j : ℝ)
  have hs := integrable_finsetSum (univ.erase i) fun j _ => hj j
  have h := integral_gaussian_deriv_zero (integrable_heProduct (lower d i))
    (hs.sub' (integrable_heProduct d)) (deriv_heProduct d i hi)
  rw [integral_sub hs (integrable_heProduct d), integral_finsetSum _ (fun j _ => hj j),
    sub_eq_zero] at h
  simpa only [integral_const_mul] using h.symm

end
end GraphClustering.Cycle.Multi
