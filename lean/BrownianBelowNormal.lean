module

public import ReflectionBrownian

/-! Two estimates for a Brownian increment. The sixth moment controls the
one-step crossing error. The Gaussian density controls the probability
of ending within a short interval after an independent time segment. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
namespace GraphClustering.BrownianBelow

open Real MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal Classical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {T : ℝ≥0} {Z : Ω → ℝ} {C : ℝ}

theorem normal_integrable (h : HasLaw Z (gaussianReal 0 T) P) : Integrable Z P :=
  h.integrable (memLp_one_iff_integrable.mp (memLp_id_gaussianReal' _ (by simp)))

theorem centered (h : HasLaw Z (gaussianReal 0 T) P) : ∫ ω, Z ω ∂P = 0 :=
  (h.integral_comp (f := id) measurable_id.aestronglyMeasurable).trans integral_id_gaussianReal

def sixth (C : ℝ) : ℝ :=
  (√C)^6 * ∫ x, |x|^6 ∂gaussianReal 0 1

theorem sixth_nonneg (C : ℝ) : 0 ≤ sixth C := by
  exact mul_nonneg (by positivity) (integral_nonneg fun _ => by positivity)

theorem normal_moment (h : HasLaw Z (gaussianReal 0 T) P) (hC : (T:ℝ) ≤ C) :
    Integrable (fun ω => |Z ω|^6) P ∧ (∫ ω, |Z ω|^6 ∂P) ≤ sixth C := by
  have hm : MemLp Z ((6:ℕ):ℝ≥0∞) P := h.memLp (memLp_id_gaussianReal' _ (by simp))
  refine ⟨by simpa only [norm_eq_abs] using hm.integrable_norm_pow (by decide),?_⟩
  have hd : HasLaw (fun x : ℝ => √T * x) (gaussianReal 0 T) (gaussianReal 0 1) := by
    refine ⟨by fun_prop,?_⟩
    rw [gaussianReal_map_const_mul,mul_zero,mul_one]
    congr 1
    exact NNReal.eq (sq_sqrt (NNReal.coe_nonneg _))
  have hi (t : ℝ≥0) : AEStronglyMeasurable (fun x : ℝ => |x|^6) (gaussianReal 0 t) :=
    (by fun_prop : Measurable (fun x : ℝ => |x|^6)).aestronglyMeasurable
  have he := (h.integral_comp (hi T)).trans (hd.integral_comp (hi T)).symm
  simp only [Function.comp_apply,abs_mul,abs_of_nonneg (sqrt_nonneg _),mul_pow,
    integral_const_mul] at he
  exact he.trans_le (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (sqrt_nonneg _) (sqrt_le_sqrt hC) 6)
    (integral_nonneg fun _ => by positivity))

theorem normal_interval (hT : 0 < T) {a d : ℝ} (hd : 0 ≤ d) :
    (gaussianReal 0 T).real (Set.Icc a (a+d)) ≤ d / √(2 * π * T) := by
  have hpdf (x : ℝ) : gaussianPDFReal 0 T x ≤ (√(2*π*T))⁻¹ := by
    unfold gaussianPDFReal
    exact mul_le_of_le_one_right (by positivity)
      (exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
        (by positivity)))
  rw [Measure.real,gaussianReal_apply_eq_integral 0 hT.ne',
    ENNReal.toReal_ofReal (integral_nonneg fun _ => gaussianPDFReal_nonneg _ _ _)]
  apply le_trans (setIntegral_mono_on (integrable_gaussianPDFReal 0 T).integrableOn
    (integrableOn_const measure_Icc_lt_top.ne) measurableSet_Icc (fun x _ => hpdf x))
  rw [setIntegral_const, volume_real_Icc_of_le (le_add_of_nonneg_right hd),add_sub_cancel_left,
    smul_eq_mul,div_eq_mul_inv]

end GraphClustering.BrownianBelow
end
