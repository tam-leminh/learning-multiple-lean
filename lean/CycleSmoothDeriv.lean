module

public import CycleSmoothLaw
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
Appendix P, Lean Lemma 22(iii). Differentiate the Gaussian convolution on
bounded Borel sets. This suffices for total variation by inner regularity.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace GraphClustering.Cycle
noncomputable section
variable {ι : Type*} [Fintype ι]

private theorem smoothDensity_contDiff (η : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (Function.uncurry (smoothDensity (ι := ι) η)) := by
  unfold Function.uncurry smoothDensity gaussianPDFReal
  simp only [div_eq_mul_inv]
  fun_prop

theorem smoothTest_contDiff (η : ℝ) {s : Set (ι → ℝ)} (hs : Bornology.IsBounded s) :
    ContDiff ℝ 2 (smoothTest η s) := by
  exact ContDiff.parametric_integral (n := 2) (f := smoothDensity η)
    hs.isCompact_closure subset_closure hs.measure_lt_top.ne (smoothDensity_contDiff η)

private theorem gaussianPDFReal_hasDerivAt_mean (η x y : ℝ) :
    HasDerivAt (fun z => gaussianPDFReal z ⟨η ^ 2, sq_nonneg _⟩ y)
      (gaussianPDFReal x ⟨η ^ 2, sq_nonneg _⟩ y * ((y - x) / η ^ 2)) x := by
  have h := (((((hasDerivAt_id' x).const_sub y).fun_pow 2).fun_neg.div_const
    (2 * η ^ 2)).exp).const_mul (Real.sqrt (2 * Real.pi * η ^ 2))⁻¹
  let p (z : ℝ) := (Real.sqrt (2 * Real.pi * η ^ 2))⁻¹ *
    Real.exp (-(y - z) ^ 2 / (2 * η ^ 2))
  change HasDerivAt p (p x * ((y - x) / η ^ 2)) x
  unfold p
  convert h using 1
  ring

variable [DecidableEq ι]

/-- Coordinate derivative, with the other coordinates held fixed. -/
def coordDeriv (i : ι) (f : (ι → ℝ) → ℝ) (x : ι → ℝ) : ℝ :=
  fderiv ℝ f x (Pi.single i 1)

/-- Two successive coordinate derivatives give the corresponding Hessian entry. -/
theorem coordDeriv_twice_eq {φ : (ι → ℝ) → ℝ} (hφ : ContDiff ℝ 2 φ)
    (i j : ι) (x : ι → ℝ) :
    coordDeriv j (coordDeriv i φ) x =
      fderiv ℝ (fderiv ℝ φ) x (Pi.single j 1) (Pi.single i 1) := by
  have hd : ContDiff ℝ 1 (fderiv ℝ φ) :=
    (contDiff_succ_iff_fderiv (n := 1) |>.mp hφ).2.2
  unfold coordDeriv
  rw [fderiv_clm_apply (hd.differentiable_one x)
    (differentiableAt_const (Pi.single i (1 : ℝ)))]
  simp

private theorem coordDeriv_integral (i : ι) (x : ι → ℝ)
    {s : Set (ι → ℝ)} (hs : Bornology.IsBounded s) {f : (ι → ℝ) → (ι → ℝ) → ℝ}
    (hf : ContDiff ℝ 1 (Function.uncurry f)) :
    coordDeriv i (fun u => ∫ y in s, f u y) x =
      ∫ y in s, coordDeriv i (fun u => f u y) x := by
  have hd := hasFDerivAt_integral_of_contDiffOn (f := f) (x₀ := x)
    Filter.univ_mem hs.isCompact_closure (μ := volume) hs.measure_lt_top.ne subset_closure
    hf.contDiffOn
  have hc : ContinuousOn (fun p => fderiv ℝ (fun u => f u p.2) p.1) (Set.univ ×ˢ closure s) :=
    (ContDiffOn.fderiv_left (f := f) (n := 0) isOpen_univ hf.contDiffOn).continuousOn
  have hi : IntegrableOn (fun y => fderiv ℝ (fun u => f u y) x) (closure s) :=
    ContinuousOn.integrableOn_compact hs.isCompact_closure
      (hc.comp (f := fun y => (x, y)) (by fun_prop) (fun y hy => ⟨Set.mem_univ _, hy⟩))
  unfold coordDeriv
  rw [hd.fderiv, ContinuousLinearMap.integral_apply (hi.mono_set subset_closure)]

private theorem coordDeriv_density (η : ℝ) (i : ι) (x y : ι → ℝ) :
    coordDeriv i (fun u => smoothDensity η u y) x =
      smoothDensity η x y * ((y i - x i) / η ^ 2) := by
  let v : ℝ≥0 := ⟨η ^ 2, sq_nonneg _⟩
  let p (j : ι) (u : ι → ℝ) := gaussianPDFReal (u j) v (y j)
  have hd (j : ι) : HasFDerivAt (p j)
      ((p j x * ((y j - x j) / η ^ 2)) • ContinuousLinearMap.proj j) x :=
    (gaussianPDFReal_hasDerivAt_mean η (x j) (y j)).comp_hasFDerivAt_of_eq
      (𝕜 := ℝ) (f := fun u : ι → ℝ => u j) x (hasFDerivAt_apply (𝕜 := ℝ) j x) rfl
  have hp := HasFDerivAt.finsetProd (u := Finset.univ) (g := p) (fun j _ => hd j)
  change fderiv ℝ (fun u => ∏ j, p j u) x (Pi.single i 1) =
    (∏ j, p j x) * ((y i - x i) / η ^ 2)
  rw [hp.fderiv, sum_apply, Finset.sum_eq_single i]
  · simp only [smul_apply, ContinuousLinearMap.proj_apply,
      Pi.single_eq_same, smul_eq_mul, mul_one]
    rw [← Finset.mul_prod_erase _ (fun j => p j x) (Finset.mem_univ i)]
    ring
  · intro j _ hji
    simp [hji]
  · simp

private theorem coordDeriv_density_mul (η : ℝ) (i j : ι) (x y : ι → ℝ) :
    coordDeriv j (fun u => smoothDensity η u y * ((y i - u i) / η ^ 2)) x =
      smoothDensity η x y * (((y i - x i) / η ^ 2) * ((y j - x j) / η ^ 2) -
        (if i = j then 1 else 0) / η ^ 2) := by
  have hf : DifferentiableAt ℝ (fun u => smoothDensity η u y) x := by
    have hpair : ContDiff ℝ 1 (fun u : ι → ℝ => (u, y)) := by fun_prop
    exact ((smoothDensity_contDiff η (n := 1)).comp hpair).differentiable_one x
  have hg := ((hasFDerivAt_apply (𝕜 := ℝ) i x).const_sub (y i)).mul_const (η ^ 2)⁻¹
  have hd := hf.hasFDerivAt.fun_mul hg
  have h := coordDeriv_density η j x y
  unfold coordDeriv at *
  simp only [div_eq_mul_inv] at h ⊢
  rw [hd.fderiv]
  simp only [add_apply, smul_apply, neg_apply, ContinuousLinearMap.proj_apply,
    Pi.single_apply, smul_eq_mul, h]
  ring

theorem coordDeriv_smoothTest (η : ℝ) {s : Set (ι → ℝ)} (hs : Bornology.IsBounded s)
    (i : ι) (x : ι → ℝ) :
    coordDeriv i (smoothTest η s) x =
      ∫ y in s, smoothDensity η x y * ((y i - x i) / η ^ 2) := by
  unfold smoothTest
  rw [coordDeriv_integral i x hs (smoothDensity_contDiff η)]
  exact integral_congr_ae (ae_of_all _ (coordDeriv_density η i x))

theorem coordDeriv_twice_smoothTest (η : ℝ) {s : Set (ι → ℝ)} (hs : Bornology.IsBounded s)
    (i j : ι) (x : ι → ℝ) :
    coordDeriv j (coordDeriv i (smoothTest η s)) x =
      ∫ y in s, smoothDensity η x y *
        (((y i - x i) / η ^ 2) * ((y j - x j) / η ^ 2) - (if i = j then 1 else 0) / η ^ 2) := by
  let f (u y : ι → ℝ) := smoothDensity η u y * ((y i - u i) / η ^ 2)
  have hf : ContDiff ℝ 1 (Function.uncurry f) := by
    apply (smoothDensity_contDiff η (n := 1)).mul
    simp only [div_eq_mul_inv]
    fun_prop
  rw [funext (coordDeriv_smoothTest η hs i), coordDeriv_integral j x hs hf]
  exact integral_congr_ae (ae_of_all _ (coordDeriv_density_mul η i j x))

end
end GraphClustering.Cycle
