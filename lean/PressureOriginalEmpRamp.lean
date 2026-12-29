module
public import PressureOriginalEmpMeas

/-! Approximate a closed upper tail from above by continuous tests. This
also covers a loading distribution with atoms at the threshold. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
namespace GraphClustering.Pressure.Original

open MeasureTheory Real Finset LocalLaw PairTest Filter
open scoped ENNReal Topology

variable {ℓ n : ℕ} {P : Population ℓ} {R K : ℝ}

private def ramp (t : ℝ) (m : ℕ) (b : ℝ) : ℝ :=
  max 0 (min 1 (1 + m * (√b - t)))

private theorem ramp_bound (t : ℝ) (m : ℕ) (b : ℝ) : |ramp t m b| ≤ 1 := by
  unfold ramp
  rw [abs_of_nonneg (le_max_left _ _)]
  exact max_le zero_le_one (min_le_left _ _)

private def rampTest (ℓ : ℕ) (t : ℝ) (m : ℕ) : Empirical.Test ℓ where
  val _ := ramp t m
  cont _ := by unfold ramp; fun_prop
  bound _ b _ := (ramp_bound t m b).trans (by norm_num)

private theorem ramp_lim (t b : ℝ) :
    Tendsto (fun m => ramp t m b) atTop (𝓝 (threshold t b)) := by
  have he : ∀ᶠ m : ℕ in atTop, threshold t b = ramp t m b := by
    unfold ramp threshold
    by_cases h : t ≤ √b
    · refine Eventually.of_forall fun m => ?_
      have he : 1 ≤ 1 + (m:ℝ)*(√b-t) := le_add_of_nonneg_right
        (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr h))
      rw [ite_eq_left h,min_eq_left he,max_eq_right zero_le_one]
    have hd := sub_pos.mpr (not_le.mp h)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (1 / (t-√b)))] with m hm
    rw [ite_eq_right h,max_eq_left (min_le_of_right_le (by
      linarith only [(div_le_iff₀ hd).mp hm]))]
  exact tendsto_const_nhds.congr' he

private theorem ramp_integral_lim (t : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Tendsto (fun m => ∫ b, ramp t m b ∂μ) atTop (𝓝 (∫ b, threshold t b ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
    (fun m => (show Continuous (ramp t m) by unfold ramp; fun_prop).aestronglyMeasurable)
    (integrable_const _) (fun m => ae_of_all _ fun b => ?_) (ae_of_all _ (ramp_lim t))
  rw [Real.norm_eq_abs]; exact ramp_bound t m b

private theorem ramp_gap_lim (P : Population ℓ) (v : Vertex n ℓ) (k : ℕ) (t : ℝ) :
    Tendsto (fun m => gap P v k (ramp t m)) atTop (𝓝 (U P v k t)) := by
  rw [U_eq_gap]
  unfold gap
  refine Tendsto.sub (Tendsto.const_mul _ (tendsto_finsetSum _ fun i _ => ?_))
    (tendsto_finsetSum _ fun a _ => (ramp_integral_lim t (P.b a)).const_mul _)
  by_cases h : Empirical.deg v i = k
  · simp only [ite_eq_left h]; exact ramp_lim _ _
  · simp only [ite_eq_right h]; exact tendsto_const_nhds

private theorem ramp_gap_eq (P : Population ℓ) (v : Vertex n ℓ) (k m : ℕ) (t : ℝ) (hn : 0 < n) :
    gap P v k (ramp t m) = (n : ℝ)⁻¹ * (rampTest ℓ t m).error P k v := by
  have hr : (rampTest ℓ t m).rate P k =
      ∑ a, P.η.1 a * Degree.phi (P.η.2 a) k * ∫ b, ramp t m b ∂P.b a := by
    rw [Empirical.Test.rate, Empirical.target, Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_bool]
    simp only [Empirical.Test.avg,rampTest,Degree.labelWeight]
    ring
  rw [Empirical.Test.error_eq, hr, mul_sub, inv_mul_cancel_left₀ (by positivity : (n:ℝ) ≠ 0)]
  simp only [gap, slice, Empirical.Test.atVertex, rampTest]

theorem U_meas_vertex (P : Population ℓ) (n k : ℕ) (t : ℝ) :
    Measurable (fun v : Vertex n ℓ => U P v k t) := by
  have h := (U_joint P n k).comp (show Measurable (fun v : Vertex n ℓ => (v,t)) by fun_prop)
  simp only [Function.comp_def] at h
  exact h

/-- The same geometric variance majorant applies at every threshold,
including atoms and zero. -/
theorem U_variance [NeZero ℓ] (h : Empirical.Regime P n R) (k : ℕ) (t : ℝ) :
    (∫ v, U P v k t ^ 2 ∂Empirical.law P n) ≤ Empirical.risk R / n / 2^k := by
  have := h.prob
  have hn := h.pos
  let B := (n : ℝ)⁻¹ * n + ∑ a, |P.η.1 a * Degree.phi (P.η.2 a) k|
  let F (m : ℕ) (v : Vertex n ℓ) := gap P v k (ramp t m) ^ 2
  have hm (m : ℕ) : Measurable (F m) := by
    simp only [F, ramp_gap_eq P _ _ _ _ hn]
    exact (((rampTest ℓ t m).meas_error P k).const_mul _).pow_const _
  have hb (m : ℕ) : ∀ᵐ v ∂Empirical.law P n, ‖F m v‖ ≤ B ^ 2 := by
    refine ae_of_all _ fun v => ?_
    unfold F
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (gap_bound P v k (ramp_bound t m)) 2
  have hl : Tendsto (fun m => ∫ v, F m v ∂Empirical.law P n) atTop
      (𝓝 (∫ v, U P v k t ^ 2 ∂Empirical.law P n)) :=
    tendsto_integral_of_dominated_convergence (fun _ => B^2)
      (fun m => (hm m).aestronglyMeasurable) (integrable_const _) hb
      (ae_of_all _ fun v => (ramp_gap_lim P v k t).pow 2)
  refine le_of_tendsto hl (Eventually.of_forall fun m => ?_)
  simp only [F, ramp_gap_eq P _ _ _ _ hn, mul_pow, integral_const_mul]
  exact (mul_le_mul_of_nonneg_left ((rampTest ℓ t m).variance h k)
    (sq_nonneg _)).trans_eq (by field_simp)

end GraphClustering.Pressure.Original
end
