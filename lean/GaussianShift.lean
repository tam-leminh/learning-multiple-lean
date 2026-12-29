module

public import AngleSlice

/-! Gaussian location densities and products under a common observation law. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real InnerProductSpace ContinuousLinearMap GraphClustering.Probe
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Angular

variable {n p : ℕ}
variable {I : Type} [Fintype I]


def likelihood (m x : V I) := ex (⟪m,x⟫ - ‖m‖^2/2)

theorem mlike {Ω : Type} [MeasurableSpace Ω] {m x : Ω → V I} (hm : Measurable m)
    (hx : Measurable x) : Measurable (fun z => likelihood (m z) (x z)) := by
  have h : Continuous (fun z : V I × V I => ⟪z.1,z.2⟫) := by fun_prop
  exact mex ((h.measurable.comp (hm.prodMk hx)).sub ((hm.norm.pow_const 2).div_const 2))

theorem shift_real (m : ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, ex (m*x - m^2/2)*f x ∂gaussianReal 0 1) =
      ∫⁻ x, f (x+m) ∂gaussianReal 0 1 := by
  have he (x : ℝ) : gaussianPDF 0 1 x * ex (m*x-m^2/2) = gaussianPDF m 1 x := by
    simp only [gaussianPDF_def,gaussianPDFReal_def,ex,NNReal.coe_one,mul_one,sub_zero]
    rw [← ENNReal.ofReal_mul (by positivity),mul_assoc,← exp_add]
    congr 3
    ring
  have hm : Measurable (fun x => ex (m*x-m^2/2)*f x) :=
    (mex (by fun_prop)).mul hf
  rw [← lintegral_map hf (show Measurable (fun x : ℝ => x+m) by fun_prop),
    gaussianReal_map_add_const,zero_add,gaussianReal_of_var_ne_zero m one_ne_zero,
    gaussianReal_of_var_ne_zero 0 one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hf,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hm]
  simp only [Pi.mul_apply,← mul_assoc,he]

theorem shift_fin (m : E n) {f : E n → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, likelihood m z * f z ∂stdGaussian (E n)) =
      ∫⁻ z, f (z+m) ∂stdGaussian (E n) := by
  by_cases hm : m = 0
  · simp [hm,likelihood,ex_zero]
  let u := direction m
  have hu : ‖u‖ = 1 := unit hm
  have h : Measurable (fun z => likelihood m z * f z) :=
    (mlike measurable_const measurable_id).mul hf
  rw [split_gaussian hu _ h,split_gaussian hu (fun z => f (z+m)) (hf.comp (by fun_prop : Measurable
    (fun z => z+m)))]
  apply lintegral_congr
  intro g
  have hs (x : ℝ) : ⟪m,splice u g x⟫ = ‖m‖*x := by
    have he := splice_dot hu g x
    rw [show u = direction m by rfl] at he
    change ⟪‖m‖⁻¹ • m,splice u g x⟫ = x at he
    rw [real_inner_smul_left] at he
    exact (mul_inv_cancel_left₀ (norm_ne_zero_iff.mpr hm) _).symm.trans (congrArg (‖m‖ * ·) he)
  have ha (x : ℝ) : splice u g (x+‖m‖) = splice u g x + m := by
    rw [splice,splice,add_smul,← add_assoc]
    simp [u,direction,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hm)]
  have hi := shift_real ‖m‖ (f := fun x => f (splice u g x))
    (hf.comp (show Measurable (splice u g) by unfold splice; fun_prop))
  simpa only [likelihood,hs,ha] using hi

theorem shift (m : V I) {f : V I → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, likelihood m z * f z ∂stdGaussian (V I)) =
      ∫⁻ z, f (z+m) ∂stdGaussian (V I) := by
  let e : E (Fintype.card I) ≃ₗᵢ[ℝ] V I :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Fintype.equivFin I).symm
  have h : Measurable (fun z => likelihood m z * f z) :=
    (mlike measurable_const measurable_id).mul hf
  have h' : Measurable (fun z => f (z+m)) := hf.comp (measurable_id.add measurable_const)
  have he (x) : likelihood m (e x) = likelihood (e.symm m) x := by
    unfold likelihood
    rw [e.symm.norm_map,← e.inner_map_map (e.symm m),e.apply_symm_apply]
  rw [← stdGaussian_map e,lintegral_map h e.continuous.measurable,
    lintegral_map h' e.continuous.measurable]
  simp only [he]
  simpa only [Function.comp_def,map_add,e.apply_symm_apply] using
    shift_fin (e.symm m) (hf.comp e.continuous.measurable)

theorem like_product (a b z : V I) :
    likelihood a z * likelihood b z = ex ⟪a,b⟫ * likelihood (a+b) z := by
  unfold likelihood
  rw [← ex_mul,← ex_mul,norm_add_sq_real,inner_add_left]
  congr 1
  ring

theorem kernel (a b : V I) {f : V I → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, likelihood a z * likelihood b z * f z ∂stdGaussian (V I)) =
      ex ⟪a,b⟫ * ∫⁻ z, f (z+(a+b)) ∂stdGaussian (V I) := by
  simp only [like_product,mul_assoc]
  rw [lintegral_const_mul' _ _ (ex_finite _),shift _ hf]

theorem linear_exp (a : V I) :
    (∫⁻ z, ex ⟪a,z⟫ ∂stdGaussian (V I)) = ex (‖a‖^2/2) := by
  have he := shift a (measurable_const (a := (1 : ℝ≥0∞)))
  simp only [mul_one,lintegral_const,measure_univ] at he
  have hh (z : V I) : ex ⟪a,z⟫ = ex (‖a‖^2/2) * likelihood a z := by
    rw [likelihood,← ex_mul,add_sub_cancel]
  simp_rw [hh]
  rw [lintegral_const_mul' _ _ (ex_finite _),he,mul_one]

end GraphClustering.Angular
end
