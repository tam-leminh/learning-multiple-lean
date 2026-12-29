module

public import CycleEigen
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! The tests in (65) need only bounded first derivatives. Their values
are allowed to grow linearly. -/

@[expose] public section
open Finset MeasureTheory
namespace GraphClustering.Cycle
noncomputable section

variable {σ I : Type*} [Fintype σ] [Fintype I] [DecidableEq I]

theorem abs_le_of_coordDeriv_bound {ψ : (I → ℝ) → ℝ} (hψ : Differentiable ℝ ψ)
    {B : ℝ} (hB : ∀ j x, |coordDeriv j ψ x| ≤ B) (x : I → ℝ) :
    |ψ x| ≤ |ψ 0| + ∑ j, |x j| * B := by
  have hd (t : ℝ) : HasDerivAt (fun u : ℝ => ψ (u • x)) (fderiv ℝ ψ (t • x) x) t := by
    have hs := (hasDerivAt_id' t).smul_const x
    rw [one_smul] at hs
    exact (hψ (t • x)).hasFDerivAt.comp_hasDerivAt t hs
  obtain ⟨t, _, ht⟩ := exists_hasDerivAt_eq_slope (fun u : ℝ => ψ (u • x))
    (fun t : ℝ => fderiv ℝ ψ (t • x) x) (show (0 : ℝ) < 1 by norm_num)
    (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => hd t)
  simp only [one_smul, zero_smul, sub_zero, div_one] at ht
  refine (show |ψ x| ≤ |ψ 0| + |ψ x - ψ 0| by
    simpa using abs_add_le (ψ 0) (ψ x - ψ 0)).trans (add_le_add_right ?_ _)
  rw [← ht]
  rw [congrArg (fderiv ℝ ψ (t • x)) (pi_eq_sum_univ' x), map_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [map_smul, smul_eq_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (hB j _) (abs_nonneg _)

theorem NoisePoly.integrable_test {X : (σ → ℝ) → I → ℝ}
    (hX : ∀ j, NoisePoly (fun z => X z j)) {f : (σ → ℝ) → ℝ} (hf : NoisePoly f)
    {ψ : (I → ℝ) → ℝ} (hψ : Differentiable ℝ ψ)
    {B : ℝ} (hB : ∀ j x, |coordDeriv j ψ x| ≤ B) :
    Integrable (fun z => f z * ψ (X z)) (noise σ) := by
  have hdX : Differentiable ℝ X := differentiable_pi.mpr fun j => (hX j).diff
  have hi : Integrable (fun z => |f z| * |ψ 0| + ∑ j, |f z * X z j| * B) (noise σ) :=
    (hf.integrable.abs.mul_const _).add (integrable_finsetSum _ fun j _ =>
      ((hf.mul (hX j)).integrable.abs.mul_const _))
  refine hi.mono' (hf.diff.continuous.mul (hψ.continuous.comp hdX.continuous)).aestronglyMeasurable
    (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  refine (mul_le_mul_of_nonneg_left (abs_le_of_coordDeriv_bound hψ hB (X z))
    (abs_nonneg (f z))).trans_eq ?_
  simp only [mul_add, mul_sum, abs_mul, mul_assoc]

end
end GraphClustering.Cycle
