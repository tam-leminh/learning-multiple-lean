module

public import PressureConditional
public import PressureOriginalMuBase
public import PressureOriginalLog

/-! Original angular argument, Steps 4 and 5. Integrate the two loading
laws at fixed degree before taking the mixed Poisson average. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory GraphClustering.Degree
open scoped Topology Classical
namespace GraphClustering.Pressure.Original

variable {k : ℕ} {h b ρ γ : ℝ} {ℓ : ℕ}
  {η : Param ℓ} {e e' : Triple ℓ} {μ ν : ℕ → Measure ℝ}

theorem integrate_error {m : Measure ℝ} [IsProbabilityMeasure m] (hs : supported m)
    (a : Coeff) (u : ℝ) :
    (∫ z, u + a.error m z ∂m) = u := by
  have hl : Integrable (fun z => z) m := loading_integrable hs (by fun_prop)
  have hq : Integrable (fun z : ℝ => z^2) m := loading_integrable hs (by fun_prop)
  have hw : Integrable (fun z : ℝ => z^4) m := loading_integrable hs (by fun_prop)
  have hl' := (hl.sub (integrable_const (first m))).const_mul a.l
  have hq' := (hq.sub (integrable_const (second m))).const_mul a.q
  have hw' := (hw.sub (integrable_const (fourth m))).const_mul a.w
  erw [show (fun z => u + a.error m z) = fun z => u +
      (a.l*(z-first m) + a.q*(z^2-second m) + a.w*(z^4-fourth m)) from rfl,
    integral_add (integrable_const _) ((hl'.add hq').add hw'),
    integral_add (hl'.add hq') hw',integral_add hl' hq']
  simp only [Pi.sub_apply, integral_const_mul, integral_sub hl (integrable_const _),
    integral_sub hq (integrable_const _),integral_sub hw (integrable_const _),
    integral_const, probReal_univ,one_smul,first,second,fourth,sub_self,mul_zero,add_zero]

theorem cosh_poly (k : ℕ) (h y : ℝ) :
    poly k (tanh h) y * cosh h ^ k = cosh (k*h) + y * sinh (k*h) := by
  have hc := cosh_pos h
  have hp : (1+tanh h)^k * cosh h ^ k = exp (k*h) := by
    rw [← mul_pow,add_mul,one_mul,tanh_eq_sinh_div_cosh,div_mul_cancel₀ _ hc.ne',
      Real.cosh_add_sinh,Real.exp_natCast_mul]
  have hm : (1-tanh h)^k * cosh h ^ k = exp (-(k*h)) := by
    rw [← mul_pow,sub_mul,one_mul,tanh_eq_sinh_div_cosh,div_mul_cancel₀ _ hc.ne',
      Real.cosh_sub_sinh,← mul_neg,Real.exp_natCast_mul]
  rw [poly,evenP,oddP,Real.cosh_eq ((k:ℝ)*h),Real.sinh_eq ((k:ℝ)*h),← hp,← hm]
  ring

theorem original_load (hm : Laws η e μ) (hn : Laws η e' ν) (hp : LoadingPair μ ν b γ)
    (hh : 0 ≤ h) (hb : 0 ≤ b) (k : ℕ) :
    0 ≤ (∫ z, log (site (ν k) k (tanh h) b z) + k*log (cosh h) ∂μ k) ∧
    (∫ z, log (site (ν k) k (tanh h) b z) + k*log (cosh h) ∂μ k) ≤
      log (cosh (k*h) + b * crossR η e e' k * sinh (k*h)) +
        b^2*crossQ η e e' k/2 - γ*(Degree.avg η e.1 k-1) := by
  have := hm.prob k
  have := hn.prob k
  have hc : 1 ≤ cosh h := by
    rw [Real.cosh_eq]
    linarith [Real.add_one_le_exp h,Real.add_one_le_exp (-h)]
  have hx := tanh_nonneg hh
  have ht := (ratio_bounds k hx).1
  have hu := (poly_nonneg k hx).1
  have hsite (z : ℝ) (hz : 0 ≤ z) : 1 ≤ site (ν k) k (tanh h) b z := by
    rw [site_eq (hn.bounds k) k hx]
    exact one_le_mul_of_one_le_of_one_le hu (kernel_one (hn.bounds k) ht hb hz)
  constructor
  · apply integral_nonneg_of_ae
    filter_upwards [hm.bounds k] with z hz
    exact add_nonneg (log_nonneg (hsite z hz.1))
      (mul_nonneg (by positivity) (log_nonneg (hc)))
  obtain ⟨a,ha⟩ := load_at hm hn hp k hx hb
  let u := log (cosh (k*h) + b * crossR η e e' k * sinh (k*h)) +
        b^2*crossQ η e e' k/2 - γ*(Degree.avg η e.1 k-1)
  have hmaj : Integrable (fun z => u + a.error (μ k) z) (μ k) :=
    loading_integrable (hm.bounds k) (by unfold Coeff.error; fun_prop)
  have hpos : 0 < poly k (tanh h) (b * crossR η e e' k) := by
    have hcr := (cross_bounds hm hn k).1
    have ho := (poly_nonneg k hx).2.1
    unfold poly
    exact add_pos_of_pos_of_nonneg (zero_lt_one.trans_le hu) (by positivity)
  have hbnd (z : ℝ) (hz : z ∈ Set.Icc (0:ℝ) (√2)) :
      log (site (ν k) k (tanh h) b z) + k*log (cosh h) ≤ u + a.error (μ k) z := by
    have hu' := site_bound (hn.bounds k) (hm.bounds k) k hx hb hz ha
    rw [hm.r, hn.r, hm.q, hn.q] at hu'
    unfold u
    rw [← cosh_poly, Real.log_mul hpos.ne' (pow_pos (cosh_pos _) _).ne', Real.log_pow]
    unfold crossQ crossR
    linarith only [hu']
  have hi : Integrable (logCosh (ν k) k h b) (μ k) :=
    loading_integrable (hm.bounds k)
      (continuous_iff_continuousAt.mpr fun z =>
        (logCosh_hasDerivAt (hn.bounds k) k h b z).continuousAt)
  have hi' : Integrable (fun z => log (site (ν k) k (tanh h) b z) +
      k*log (cosh h)) (μ k) := hi.congr (ae_of_all _ (logCosh_site (hn.bounds k) k h b))
  exact (integral_mono_ae hi' hmaj ((hm.bounds k).mono hbnd)).trans_eq
      (integrate_error (hm.bounds k) a u)

end GraphClustering.Pressure.Original
end
