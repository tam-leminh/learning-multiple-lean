module

public import CycleEigenGrowth
public import CycleInterpolationBase

/-! Appendix P (65). Gaussian integration by parts applied to each noise
coordinate, followed by the finite-dimensional chain rule. -/

@[expose] public section
open Finset MeasureTheory
namespace GraphClustering.Cycle
noncomputable section

variable {σ I : Type*} [Fintype σ] [DecidableEq σ] [Fintype I] [DecidableEq I]

theorem coordDeriv_chain {X : (σ → ℝ) → I → ℝ} (hX : Differentiable ℝ X)
    {ψ : (I → ℝ) → ℝ} (hψ : Differentiable ℝ ψ) (l : σ) (z : σ → ℝ) :
    coordDeriv l (ψ ∘ X) z =
      ∑ j, coordDeriv l (fun y => X y j) z * coordDeriv j ψ (X z) := by
  unfold coordDeriv
  rw [fderiv_comp z (hψ (X z)) (hX z), ContinuousLinearMap.comp_apply,
    pi_eq_sum_univ' (fderiv ℝ X z (Pi.single l 1)), map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [map_smul, fderiv_apply (hX z) j]
  rfl

omit [DecidableEq σ] [Fintype I] [DecidableEq I] in
private theorem test_integrable {f : (σ → ℝ) → ℝ} (hf : NoisePoly f)
    {ψ : (σ → ℝ) → ℝ} (hψ : Continuous ψ) {C : ℝ} (hb : ∀ z, |ψ z| ≤ C) :
    Integrable (fun z => f z * ψ z) (noise σ) :=
  hf.integrable.mul_bdd hψ.aestronglyMeasurable
    (ae_of_all _ fun z => by simpa only [Real.norm_eq_abs] using hb z)

private theorem coord_stein {X : (σ → ℝ) → I → ℝ}
    (hX : ∀ j, NoisePoly (fun z => X z j)) {f : (σ → ℝ) → ℝ} (hf : NoisePoly f)
    {ψ : (I → ℝ) → ℝ} (hψ : ContDiff ℝ 1 ψ)
    {B : ℝ} (hB : ∀ j x, |coordDeriv j ψ x| ≤ B)
    (l : σ) :
    (∫ z, (z l * f z - coordDeriv l f z) * ψ (X z) ∂noise σ) =
      ∑ j, ∫ z, f z * coordDeriv l (fun y => X y j) z * coordDeriv j ψ (X z) ∂noise σ := by
  have hdX : Differentiable ℝ X := differentiable_pi.mpr fun j => (hX j).diff
  have h₁ := hf.integrable_test hX hψ.differentiable_one hB
  have h₂ := ((NoisePoly.proj l).mul hf).integrable_test hX hψ.differentiable_one hB
  have h₃ := (hf.coord l).integrable_test hX hψ.differentiable_one hB
  let T (j : I) (z : σ → ℝ) := f z * coordDeriv l (fun y => X y j) z * coordDeriv j ψ (X z)
  have hT (j : I) : Integrable (T j) (noise σ) := by
    have hc : Continuous (coordDeriv j ψ) :=
      (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
    exact test_integrable (hf.mul ((hX j).coord l)) (hc.comp hdX.continuous) (fun z => hB j (X z))
  have hd : coordDeriv l (fun z => f z * ψ (X z)) =
      fun z => coordDeriv l f z * ψ (X z) + ∑ j, T j z := by
    funext z
    change coordDeriv l (fun z => f z * (ψ ∘ X) z) z = _
    unfold coordDeriv
    rw [fderiv_fun_mul (hf.diff z) ((hψ.differentiable_one.comp hdX) z)]
    change f z * coordDeriv l (ψ ∘ X) z + ψ (X z) * coordDeriv l f z = _
    rw [coordDeriv_chain hdX hψ.differentiable_one, mul_sum, add_comm, mul_comm (ψ (X z))]
    simp only [T, mul_assoc, coordDeriv]
  have hsum := integrable_finsetSum univ (fun j _ => hT j)
  have h₂' : Integrable (fun z => z l * (f z * ψ (X z))) (noise σ) := by
    simpa only [mul_assoc] using h₂
  have hibp := noise_ibp_coord l (f := fun z => f z * ψ (X z))
    (hf.diff.mul (hψ.differentiable_one.comp hdX)) h₁ h₂'
    (by rw [hd]; exact h₃.add hsum)
  rw [hd, integral_add h₃ hsum, integral_finsetSum _ (fun j _ => hT j)] at hibp
  simp only [sub_mul, mul_assoc]
  rw [integral_sub h₂' h₃, hibp, add_sub_cancel_left]
  simp only [T, mul_assoc]

/-- Stein identity for any collection of noise polynomials with explicit
polynomial solutions of the Ornstein–Uhlenbeck equations. -/
theorem integral_test_of_ou {X D : (σ → ℝ) → I → ℝ}
    (hX : ∀ j, NoisePoly (fun z => X z j)) (hD : ∀ i, NoisePoly (fun z => D z i))
    (hou : ∀ i z, ou (fun y => D y i) z = X z i)
    (i : I) {ψ : (I → ℝ) → ℝ} (hψ : ContDiff ℝ 1 ψ)
    {B : ℝ} (hB : ∀ j x, |coordDeriv j ψ x| ≤ B) :
    (∫ z, X z i * ψ (X z) ∂noise σ) = ∑ j, ∫ z, (∑ l,
      coordDeriv l (fun y => D y i) z * coordDeriv l (fun y => X y j) z) *
        coordDeriv j ψ (X z) ∂noise σ := by
  have hdX : Differentiable ℝ X := differentiable_pi.mpr fun j => (hX j).diff
  let f (l : σ) := coordDeriv l (fun y => D y i)
  have hf (l : σ) : NoisePoly (f l) := (hD i).coord l
  have hA (l : σ) : Integrable (fun z => (z l * f l z - coordDeriv l (f l) z) * ψ (X z))
      (noise σ) := by
    simp only [sub_mul]
    exact (((NoisePoly.proj l).mul (hf l)).integrable_test hX hψ.differentiable_one hB).sub
      (((hf l).coord l).integrable_test hX hψ.differentiable_one hB)
  have hT (j : I) (l : σ) : Integrable (fun z =>
      f l z * coordDeriv l (fun y => X y j) z * coordDeriv j ψ (X z)) (noise σ) := by
    have hc : Continuous (coordDeriv j ψ) :=
      (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
    exact test_integrable ((hf l).mul ((hX j).coord l)) (hc.comp hdX.continuous) (fun z => hB j (X z))
  conv_lhs =>
    enter [2, z]
    rw [← hou i z, ou, sum_mul]
  rw [integral_finsetSum _ (fun l _ => hA l)]
  simp_rw [coord_stein hX (hf _) hψ hB]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp only [sum_mul]
  rw [integral_finsetSum _ (fun l _ => hT j l)]

theorem steinIdentity_of_ou {X D : (σ → ℝ) → I → ℝ}
    (hX : ∀ j, NoisePoly (fun z => X z j)) (hD : ∀ i, NoisePoly (fun z => D z i))
    (hou : ∀ i z, ou (fun y => D y i) z = X z i) :
    SteinIdentity (noise σ) X (fun i j z => ∑ l,
      coordDeriv l (fun y => D y i) z * coordDeriv l (fun y => X y j) z) := by
  rintro i ψ hψ _ ⟨B, hB⟩
  exact integral_test_of_ou (D := D) hX hD hou i hψ hB

/-- Equation (65) permits unbounded tests with bounded first derivatives. -/
theorem integral_unshiftedScore_test {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (M : ℕ) (a : I → ℕ → ℝ) (H : I → Matrix ι ι ℝ) (e : I → (ι × κ ↪ σ))
    (i : I) {ψ : (I → ℝ) → ℝ} (hψ : ContDiff ℝ 1 ψ)
    {B : ℝ} (hB : ∀ j x, |coordDeriv j ψ x| ≤ B) :
    (∫ z, unshiftedScore M a H e z i * ψ (unshiftedScore M a H e z) ∂noise σ) =
      ∑ j, ∫ z, scoreGamma M a H e i j z * coordDeriv j ψ (unshiftedScore M a H e z) ∂noise σ :=
  integral_test_of_ou (X := unshiftedScore M a H e) (D := inverseScore M a H e)
    (unshiftedScore_poly M a H e) (inverseScore_poly M a H e) (ou_inverseScore M a H e) i hψ hB

/-- Equation (65) for the actual unshifted Wick-cycle scores. -/
theorem steinIdentity_unshiftedScore {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (M : ℕ) (a : I → ℕ → ℝ) (H : I → Matrix ι ι ℝ) (e : I → (ι × κ ↪ σ)) :
    SteinIdentity (noise σ) (unshiftedScore M a H e) (scoreGamma M a H e) :=
  steinIdentity_of_ou (D := inverseScore M a H e) (unshiftedScore_poly M a H e)
    (inverseScore_poly M a H e) (ou_inverseScore M a H e)

end
end GraphClustering.Cycle
