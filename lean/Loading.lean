module

public import LoadingEven
public import LoadingOdd
public import LoadingOddPoint
public import LoadingMoments
public import LoadingKernel
public import LoadingConditional

/-!
Appendix R, Lean Lemma 24. The first form works directly with the common law.
The second identifies the conditional expectations on the original space.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Set
namespace GraphClustering
noncomputable section

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

private theorem pair_integrable (h : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) (Real.sqrt 2))
    {f : ℝ × ℝ → ℝ} (hf : Continuous f) : Integrable f (μ.prod μ) := by
  let I := Icc (0:ℝ) (Real.sqrt 2)
  have hp : ∀ᵐ z ∂μ.prod μ, z ∈ I ×ˢ I :=
    (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Icc.prod measurableSet_Icc)).mpr
      (h.mono fun _ hx => h.mono fun _ hy => ⟨hx, hy⟩)
  have hi : IntegrableOn f (I ×ˢ I) (μ.prod μ) :=
    hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hp] at hi

private theorem cosh_cont (b : ℝ) :
    Continuous (fun z : ℝ × ℝ => Real.cosh (b*z.1*z.2)) :=
  Real.continuous_cosh.comp ((continuous_const.mul continuous_fst).mul continuous_snd)

private theorem sinh_cont (b : ℝ) :
    Continuous (fun z : ℝ × ℝ => Real.sinh (b*z.1*z.2)) :=
  Real.continuous_sinh.comp ((continuous_const.mul continuous_fst).mul continuous_snd)

private theorem log_measurable (μ : Measure ℝ) [IsProbabilityMeasure μ] (a b : ℝ) :
    Measurable (fun x => Real.log (loadingA μ b x + a * loadingB μ b x)) := by
  have hA : Measurable (loadingA μ b) :=
    (cosh_cont b).stronglyMeasurable.integral_prod_right'.measurable
  have hB : Measurable (loadingB μ b) :=
    (sinh_cont b).stronglyMeasurable.integral_prod_right'.measurable
  exact (hA.add (measurable_const.mul hB)).log

/-- The logarithm is integrable since its argument is integrable and at least one. -/
theorem loading_log_integrable (h : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) (Real.sqrt 2))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hb1 : b ≤ 1) :
    Integrable (fun x => Real.log (loadingA μ b x + a * loadingB μ b x)) μ := by
  have hA : Integrable (loadingA μ b) μ := (pair_integrable h (cosh_cont b)).integral_prod_left
  have hB : Integrable (loadingB μ b) μ := (pair_integrable h (sinh_cont b)).integral_prod_left
  apply (hA.add (hB.const_mul a)).mono' (log_measurable μ a b).aestronglyMeasurable
  filter_upwards [h] with x hx
  obtain ⟨hl, _, hB0, _⟩ := loading_kernel_bounds h hb hb1 hx
  have hq : 0 ≤ ∫ y, y^2 ∂μ := integral_nonneg fun y => sq_nonneg y
  have h1 : 1 ≤ loadingA μ b x + a * loadingB μ b x :=
    ((le_add_of_nonneg_right (by positivity)).trans hl).trans
      (le_add_of_nonneg_right (mul_nonneg ha hB0))
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg h1)]
  exact (Real.log_le_sub_one_of_pos (zero_lt_one.trans_le h1)).trans
    (sub_le_self _ zero_le_one)

/-- Integrate a quartic upper bound using the first, second and fourth moments. -/
private theorem integrate_majorant (h : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) (Real.sqrt 2))
    {F : ℝ → ℝ} (hF : Integrable F μ) (k u v w : ℝ)
    (H : ∀ x ∈ Icc (0:ℝ) (Real.sqrt 2), F x ≤ k + u*x + v*x^2 + w*x^4) :
    (∫ x, F x ∂μ) ≤ k + u*(∫ x, x ∂μ) + v*(∫ x, x^2 ∂μ) + w*(∫ x, x^4 ∂μ) := by
  have hx : Integrable (fun x => u*x) μ := loading_integrable h (by fun_prop)
  have h₂ : Integrable (fun x => v*x^2) μ := loading_integrable h (by fun_prop)
  have h₄ : Integrable (fun x => w*x^4) μ := loading_integrable h (by fun_prop)
  have hl : Integrable (fun x => k + u*x) μ := (integrable_const k).add hx
  have hs : Integrable (fun x => k + u*x + v*x^2) μ := hl.add h₂
  calc
    _ ≤ ∫ x, k + u*x + v*x^2 + w*x^4 ∂μ :=
      integral_mono_ae hF (loading_integrable h (by fun_prop)) (h.mono H)
    _ = _ := by
      rw [integral_add hs h₄, integral_add hl h₂, integral_add (integrable_const k) hx,
        integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
        integral_const_mul]

/-- Equation (73) in terms of the common distribution of the two draws. -/
theorem loading_law_bound (h : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) (Real.sqrt 2))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hb1 : b ≤ 1) :
    let q := ∫ x, x^2 ∂μ
    let r := ∫ x, x ∂μ
    (∫ x, Real.log (loadingA μ b x + a * loadingB μ b x) ∂μ) ≤
      b^2*q^2/2 + Real.log (1+a*b*r^2) - 3/32*b^4*(q-1) := by
  intro q r
  let m := ∫ x, x^3 ∂μ
  let n := ∫ x, x^4 ∂μ
  obtain ⟨hr, hr2, hq, hq2, hrq, hv, hm, hn, hn2, hc⟩ := loading_moments h
  let d := a*b*b^2*max (21/100*m-r*q/2) 0*Real.sqrt 2/(1+a*b*r*Real.sqrt 2)
  let e := a*b*r/(1+a*b*r^2)
  let f := (a*b)^2*r^2/(2*(1+a*b*r^2)*(1+a*b*r*Real.sqrt 2))
  let k := Real.log (1+a*b*r^2)
  have heven : b^4 * (evenCoeff q * n) ≤ b^4 * evenBound q :=
    mul_le_mul_of_nonneg_left (loading_even hq hn hn2) (by positivity)
  have hodd : d*q - f*(q-r^2) ≤ b^4 * oddBound q :=
    loading_odd hr hr2 hq hq2 hrq hv hm hc ha hb
  have hsum : b^4 * (evenBound q + oddBound q) ≤ b^4 * (-(3/32)*(q-1)) :=
    mul_le_mul_of_nonneg_left (loading_constants hq hq2) (by positivity)
  refine le_trans (integrate_majorant h (loading_log_integrable h ha hb hb1)
    (k - e*r - f*r^2) (e+2*f*r) (b^2*q/2+d-f) (b^4*evenCoeff q) ?_) ?_
  · intro x hx
    obtain ⟨hl, hu, hB, hb'⟩ := loading_kernel_bounds h hb hb1 hx
    have hx2 := (pow_le_pow_left₀ hx.1 hx.2 2).trans_eq (Real.sq_sqrt (by norm_num))
    have hA : 0 < loadingA μ b x := lt_of_lt_of_le (by positivity) hl
    have hE : Real.log (loadingA μ b x) ≤ b^2*q/2*x^2 + b^4*evenCoeff q*x^4 :=
      loading_even_point hq hb hb1 hx.1 hx2 hA hu
    have hO : Real.log (1+a*loadingB μ b x/loadingA μ b x) - k ≤
        d*x^2 + e*(x-r) - f*(x-r)^2 :=
      loading_odd_point hx.1 hx.2 hr hr2 hq ha hb hl hb' hB
    have hsplit : Real.log (loadingA μ b x + a*loadingB μ b x) =
        Real.log (loadingA μ b x) + Real.log (1+a*loadingB μ b x/loadingA μ b x) := by
      rw [← Real.log_mul hA.ne' (by positivity), mul_add, mul_one, mul_div_cancel₀ _ hA.ne']
    rw [hsplit]
    linarith only [hE, hO]
  · change k - e*r - f*r^2 + (e+2*f*r)*r + (b^2*q/2+d-f)*q + b^4*evenCoeff q*n ≤
      b^2*q^2/2 + k - 3/32*b^4*(q-1)
    linarith only [heven, hodd, hsum]

/-- Lemma 24, equation (73), with conditional expectations given V.
Equality of the two laws transfers the support condition to W. -/
theorem loading_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {V W : Ω → ℝ} (hV : Measurable V) (hW : Measurable W)
    (hi : IndepFun V W P) (hlaw : P.map W = P.map V)
    (hs : ∀ᵐ ω ∂P, V ω ∈ Icc (0:ℝ) (Real.sqrt 2))
    {α β : ℝ} (ha : α ∈ Icc (0:ℝ) 1) (hb : β ∈ Icc (0:ℝ) 1) :
    let q := ∫ ω, (V ω)^2 ∂P
    let r := ∫ ω, V ω ∂P
    let A := P[fun ω => Real.cosh (β * V ω * W ω) | MeasurableSpace.comap V inferInstance]
    let B := P[fun ω => Real.sinh (β * V ω * W ω) | MeasurableSpace.comap V inferInstance]
    (∫ ω, Real.log (A ω + α * B ω) ∂P) ≤
      β^2*q^2/2 + Real.log (1+α*β*r^2) - 3/32*β^4*(q-1) := by
  intro q r A B
  let μ := P.map V
  have : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hV.aemeasurable).mpr
    inferInstance
  have h : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) (Real.sqrt 2) :=
    (ae_map_iff hV.aemeasurable measurableSet_Icc).mpr hs
  have hA : A =ᵐ[P] fun ω => loadingA μ β (V ω) := by
    have hv := loading_condExp hV hW hi (cosh_cont β).measurable
      (by rw [hlaw]; exact pair_integrable h (cosh_cont β))
    rw [hlaw] at hv
    exact hv
  have hB : B =ᵐ[P] fun ω => loadingB μ β (V ω) := by
    have hv := loading_condExp hV hW hi (sinh_cont β).measurable
      (by rw [hlaw]; exact pair_integrable h (sinh_cont β))
    rw [hlaw] at hv
    exact hv
  have hq : (∫ x, x^2 ∂μ) = q :=
    integral_map hV.aemeasurable (by fun_prop : AEStronglyMeasurable (fun x : ℝ => x^2) μ)
  have hr : (∫ x, x ∂μ) = r := integral_map hV.aemeasurable measurable_id.aestronglyMeasurable
  calc
    _ = ∫ x, Real.log (loadingA μ β x + α * loadingB μ β x) ∂μ := by
      refine Eq.trans ?_ (integral_map hV.aemeasurable
        (log_measurable μ α β).aestronglyMeasurable).symm
      apply integral_congr_ae
      filter_upwards [hA, hB] with ω he ho
      rw [he, ho]
    _ ≤ _ := by
      rw [← hq, ← hr]
      exact loading_law_bound h ha.1 hb.1 hb.2

end
end GraphClustering
