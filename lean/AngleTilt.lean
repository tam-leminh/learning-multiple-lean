module

public import AngleSplit

/-! Exact Gaussian norm integrals, including the norm of the orthogonal projection. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real InnerProductSpace ContinuousLinearMap GraphClustering.Probe
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Angular

variable {n p : ℕ}
variable {u : E p} {a : ℝ}


theorem gauss_square (ha : 0 ≤ a) :
    (∫ x : ℝ, exp (-a/2*x^2) ∂gaussianReal 0 1) = exp (-log (1+a)/2) := by
  have he := tilt_exact (-a/2) 0 (by linarith)
  have hh (x : ℝ) : -a/2 * (x^2 - 1) + 0*x = -a/2*x^2 + a/2 := by ring
  simp only [hh,show 1 - 2*(-a/2) = 1+a by ring] at he
  rw [show -log (1+a)/2 - -a/2 + (1+a)⁻¹ * 0^2/2 =
    -log (1+a)/2 + a/2 by ring] at he
  simp only [exp_add,integral_mul_const] at he
  exact mul_right_cancel₀ (exp_pos (a/2)).ne' he

theorem gauss_length (p : ℕ) (ha : 0 ≤ a) :
    (∫⁻ g, ex (-a/2*‖g‖^2) ∂stdGaussian (E p)) = ex (p*(-log (1+a)/2)) := by
  have hm : Measurable (fun g : E p => ex (-a/2*‖g‖^2)) := by unfold ex; fun_prop
  rw [← map_pi_eq_stdGaussian,lintegral_map hm (WithLp.measurable_toLp _ _)]
  have he : (∫ x : Fin p → ℝ, exp (-a/2*‖WithLp.toLp 2 x‖^2)
      ∂Measure.pi (fun _ => gaussianReal 0 1)) = exp (p*(-log (1+a)/2)) := by
    simp only [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs,mul_sum,exp_sum]
    rw [integral_fintype_prod_eq_prod (fun (_i : Fin p) (x : ℝ) => exp (-a/2*x^2))]
    simp [gauss_square ha,exp_natCast_mul]
  rw [ex_int (he.trans_ne (exp_pos _).ne'),he]
  rfl

theorem across_length (hu : ‖u‖ = 1) (ha : 0 ≤ a) :
    (∫⁻ g, ex (-a/2*‖across u g‖^2) ∂stdGaussian (E p)) =
      ex ((p-1:ℝ)*(-log (1+a)/2)) := by
  have he := gauss_length p ha
  rw [split_gaussian hu _ (by unfold ex; fun_prop)] at he
  simp only [splice_norm hu,mul_add,ex_mul] at he
  simp_rw [lintegral_const_mul' _ _ (ex_finite _)] at he
  have hx := gauss_square ha
  rw [ex_int (hx.trans_ne (exp_pos _).ne'),hx] at he
  change (∫⁻ g, ex (-a/2*‖across u g‖^2) * ex (-log (1+a)/2) ∂stdGaussian (E p)) = _ at he
  rw [lintegral_mul_const' _ _ (ex_finite _)] at he
  apply ENNReal.mul_left_inj (ex_pos (-log (1+a)/2)).ne' (ex_finite _) |>.mp
  rw [he,← ex_mul]
  congr 1
  ring

end GraphClustering.Angular
end
