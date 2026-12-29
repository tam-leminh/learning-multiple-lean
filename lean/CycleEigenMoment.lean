module

public import CycleEigenStein

/-! Equation (65) for polynomial tests, including coordinate projections.
The second bound of (66) follows from the first and the two-trace error. -/

@[expose] public section
open Finset MeasureTheory ProbabilityTheory
namespace GraphClustering.Cycle
noncomputable section

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

theorem integral_ou_mul {f g : (σ → ℝ) → ℝ} (hf : NoisePoly f) (hg : NoisePoly g) :
    (∫ z, ou f z * g z ∂noise σ) =
      ∫ z, ∑ l, coordDeriv l f z * coordDeriv l g z ∂noise σ := by
  have h₁ (l : σ) := (((NoisePoly.proj l).mul (hf.coord l)).mul hg).integrable
  have h₂ (l : σ) := (((hf.coord l).coord l).mul hg).integrable
  have h₃ (l : σ) := ((hf.coord l).mul (hg.coord l)).integrable
  have hA (l : σ) : Integrable (fun z =>
      (z l * coordDeriv l f z - coordDeriv l (coordDeriv l f) z) * g z) (noise σ) := by
    simp only [sub_mul]
    exact (h₁ l).sub (h₂ l)
  simp only [ou, sum_mul]
  rw [integral_finsetSum _ (fun l _ => hA l), integral_finsetSum _ (fun l _ => h₃ l)]
  refine sum_congr rfl fun l _ => ?_
  have hfg := (hf.coord l).mul hg
  have hb := noise_ibp_coord l hfg.diff hfg.integrable
    ((NoisePoly.proj l).mul hfg).integrable (hfg.coord l).integrable
  rw [(hf.coord l).coordMul hg] at hb
  simp only [← mul_assoc, mul_comm (g _) (coordDeriv _ _ _)] at hb
  rw [integral_add (h₃ l) (h₂ l)] at hb
  simp only [sub_mul]
  rw [integral_sub (h₁ l) (h₂ l), hb, add_sub_cancel_right]

variable {ι κ I : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (M : ℕ) (a : I → ℕ → ℝ) (H : I → Matrix ι ι ℝ) (e : I → (ι × κ ↪ σ))

theorem integral_scoreGamma (i j : I) :
    (∫ z, scoreGamma M a H e i j z ∂noise σ) =
      ∫ z, unshiftedScore M a H e z i * unshiftedScore M a H e z j ∂noise σ := by
  have h := integral_ou_mul (inverseScore_poly M a H e i) (unshiftedScore_poly M a H e j)
  simp only [ou_inverseScore] at h
  exact h.symm

theorem scoreGamma_abs_error (i j : I) {S b v : ℝ}
    (hm : |(∫ z, unshiftedScore M a H e z i * unshiftedScore M a H e z j ∂noise σ) - S| ≤ b)
    (hv : Var[scoreGamma M a H e i j; noise σ] ≤ v) :
    (∫ z, |scoreGamma M a H e i j z - S| ∂noise σ) ≤ b + Real.sqrt v := by
  let _ : IsProbabilityMeasure (noise σ) := by unfold noise; infer_instance
  let G := scoreGamma M a H e i j
  let m := ∫ z, G z ∂noise σ
  have hg : MemLp G 2 (noise σ) := (scoreGamma_poly M a H e i j).memLp _ (by simp)
  have hc : MemLp (fun z => |G z - m|) 2 (noise σ) := (hg.sub (memLp_const m)).norm
  have hvar := variance_nonneg (X := fun z => |G z - m|) (μ := noise σ)
  rw [variance_eq_sub hc] at hvar
  simp only [Pi.pow_apply, sq_abs] at hvar
  have hi := hc.integrable (by norm_num)
  rw [variance_eq_integral hg.aemeasurable] at hv
  have hs : (∫ z, |G z - m| ∂noise σ) ≤ Real.sqrt v :=
    Real.le_sqrt_of_sq_le ((sub_nonneg.mp hvar).trans hv)
  rw [← integral_scoreGamma] at hm
  calc
    _ ≤ ∫ z, b + |G z - m| ∂noise σ := by
      refine integral_mono ((hg.integrable (by norm_num)).sub (integrable_const S)).abs
        ((integrable_const _).add hi) fun z => ?_
      exact (abs_sub_le _ m S).trans (by rw [add_comm]; exact add_le_add_left hm _)
    _ ≤ _ := by
      rw [integral_add (integrable_const _) hi]
      simpa using add_le_add_right hs b

end
end GraphClustering.Cycle
