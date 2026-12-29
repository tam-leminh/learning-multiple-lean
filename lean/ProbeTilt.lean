module

public import ProbeGaussian

/-! Completing the square in one dimension and bounding the logarithm.
This includes a simultaneous linear term and either sign of tilt. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real InnerProductSpace ContinuousLinearMap
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Probe

variable {I J : Type} [Fintype I] [Fintype J]


def ex (x : ℝ) := ENNReal.ofReal (exp x)

theorem ex_mul (x y : ℝ) : ex (x+y) = ex x * ex y := by
  rw [ex, exp_add, ENNReal.ofReal_mul (exp_pos _).le]; rfl

theorem ex_mono {x y : ℝ} (h : x ≤ y) : ex x ≤ ex y :=
  ENNReal.ofReal_le_ofReal (exp_le_exp.mpr h)

theorem ex_int {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {g : Ω → ℝ}
    (h : (∫ x, exp (g x) ∂μ) ≠ 0) :
    (∫⁻ x, ex (g x) ∂μ) = ENNReal.ofReal (∫ x, exp (g x) ∂μ) :=
  (ofReal_integral_eq_lintegral_ofReal (not_imp_comm.mp integral_undef h)
    (Eventually.of_forall (fun _ => (exp_pos _).le))).symm

theorem tilt_exact (a b : ℝ) (ha : 0 < 1 - 2*a) :
    (∫ x, exp (a * (x^2 - 1) + b*x) ∂gaussianReal 0 1) =
      exp (-(log (1-2*a))/2 - a + (1-2*a)⁻¹ * b^2/2) := by
  let v : ℝ≥0 := ⟨(1-2*a)⁻¹, (inv_pos.mpr ha).le⟩
  have hv : 0 < (v:ℝ) := inv_pos.mpr ha
  have hz : v ≠ 0 := (show 0 < v from hv).ne'
  have hi : (∫ x, exp (b*x) ∂gaussianReal 0 v) = exp (↑v * b^2/2) := by
    simpa only [mgf, id_eq,zero_mul,zero_add] using congrFun (mgf_id_gaussianReal (μ := 0)
      (v := v)) b
  have hs : exp (-log (1-2*a)/2) = √(v:ℝ) := by
    rw [← log_inv, ← log_sqrt (inv_nonneg.mpr ha.le), exp_log (by positivity)]
    rfl
  change (∫ x, exp (b*x) ∂gaussianReal 0 v) = exp ((1-2*a)⁻¹ * b^2/2) at hi
  rw [exp_add, ← hi, integral_gaussianReal_eq_integral_smul one_ne_zero,
    integral_gaussianReal_eq_integral_smul hz, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [smul_eq_mul,gaussianPDFReal_def, NNReal.coe_one, mul_one,sub_zero, exp_sub,hs,
    sqrt_mul (by positivity : (0:ℝ) ≤ 2*π),mul_inv]
  have hs' := Real.sqrt_pos.mpr hv
  have h : -(x^2)/(2:ℝ) + (a*(x^2-1)+b*x) = -a + (-(x^2)/(2*↑v) + b*x) := by
    change _ = -a + (-(x^2)/(2*(1-2*a)⁻¹) + b*x)
    field_simp
    ring
  have he := congrArg exp h
  rw [exp_add _ (a*(x^2-1)+b*x),exp_add (-a),exp_add (-(x^2)/(2*↑v)) (b*x),exp_neg a] at he
  rw [mul_assoc, he]
  field_simp

theorem tilt_bound (a b : ℝ) (ha : a ≤ 1/4) :
    -(log (1-2*a))/2 - a + (1-2*a)⁻¹ * b^2/2 ≤ 4*a^2 + b^2 := by
  have hd : 0 < 1-2*a := by linarith
  have hl := log_le_sub_one_of_pos (inv_pos.mpr hd)
  rw [log_inv] at hl
  refine le_trans (b := ((1-2*a)⁻¹ - 1)/2 - a + (1-2*a)⁻¹ * b^2/2) (by linarith) ?_
  field_simp
  nlinarith [mul_nonneg (show 0 ≤ 1-4*a by linarith) (show 0 ≤ 4*a^2 + b^2 by positivity)]

theorem tilt_sum (a b : I → ℝ) (ha : ∀ k, a k ≤ 1/4) :
    (∫⁻ x : I → ℝ, ex (∑ i, (a i * (x i ^ 2 - 1) + b i * x i))
      ∂Measure.pi (fun _ => gaussianReal 0 1)) ≤ ex (∑ i, (4 * a i ^ 2 + b i ^ 2)) := by
  let c := fun i => -(log (1-2*a i))/2 - a i + (1-2*a i)⁻¹ * b i ^ 2/2
  have he : (∫ x : I → ℝ, exp (∑ i, (a i * (x i ^ 2 - 1) + b i * x i))
      ∂Measure.pi (fun _ => gaussianReal 0 1)) = exp (∑ i, c i) := by
    simp only [Real.exp_sum]
    rw [integral_fintype_prod_eq_prod
      (fun (i : I) (x : ℝ) => exp (a i * (x ^ 2 - 1) + b i * x))]
    exact prod_congr rfl fun i _ => tilt_exact _ _ (by linarith [ha i])
  rw [ex_int (he.trans_ne (exp_pos _).ne'), he]
  exact ex_mono (sum_le_sum fun i _ => tilt_bound _ _ (ha i))

end GraphClustering.Probe
end
