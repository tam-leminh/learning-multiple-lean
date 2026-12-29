module
public import PressureOriginalEmpRamp

/-! Integrating the empirical error over loading thresholds. The
second-moment calculation is uniform in the degree and the law. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
namespace GraphClustering.Pressure.Original

open MeasureTheory Real Finset LocalLaw PairTest Filter
open scoped ENNReal Topology

variable {ℓ n : ℕ} {P : Population ℓ} {R K : ℝ}

abbrev window : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) (√2))

def thresholdAbs (P : Population ℓ) (v : Vertex n ℓ) (k : ℕ) : ℝ :=
  |U P v k 0| + ∫ t, |U P v k t| ∂window

def thresholdSq (P : Population ℓ) (v : Vertex n ℓ) (k : ℕ) : ℝ :=
  U P v k 0 ^ 2 + ∫ t, U P v k t ^ 2 ∂window

theorem thresholdAbs_nn (P : Population ℓ) (v : Vertex n ℓ) (k : ℕ) :
    0 ≤ thresholdAbs P v k :=
  add_nonneg (abs_nonneg _) (integral_nonneg fun _ => abs_nonneg _)

theorem thresholdSq_nn (P : Population ℓ) (v : Vertex n ℓ) (k : ℕ) :
    0 ≤ thresholdSq P v k :=
  add_nonneg (sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)

theorem thresholdAbs_meas (P : Population ℓ) (n k : ℕ) :
    Measurable (fun v : Vertex n ℓ => thresholdAbs P v k) := by
  refine Measurable.add ?_ ?_
  · simpa only [Real.norm_eq_abs] using (U_meas_vertex P n k 0).norm
  have hm : Measurable (Function.uncurry (fun (v : Vertex n ℓ) t => |U P v k t|)) :=
    by
      change Measurable (fun z : Vertex n ℓ × ℝ => |U P z.1 k z.2|)
      simpa only [Real.norm_eq_abs] using (U_joint P n k).norm
  exact (hm.stronglyMeasurable.integral_prod_right (ν := window)).measurable

private theorem integrable_sq {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {f : α → Vertex n ℓ} {g : α → ℝ}
    (hf : Measurable f) (hg : Measurable g) (P : Population ℓ) (k : ℕ) :
    Integrable (fun a => U P (f a) k (g a)^2) μ := by
  let B := (n : ℝ)⁻¹ * n + ∑ a, |P.η.1 a * Degree.phi (P.η.2 a) k|
  have hm := (U_joint P n k).comp (hf.prodMk hg)
  simp only [Function.comp_def] at hm
  refine Integrable.of_bound (hm.pow_const 2).aestronglyMeasurable (B^2)
    (ae_of_all _ fun a => ?_)
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (U_bound P (f a) k (g a)) _

theorem window_bound : window.real Set.univ ≤ 2 := by
  rw [window, measureReal_restrict_apply_univ, Real.volume_real_Ioc, sub_zero,
    max_eq_left (Real.sqrt_nonneg _)]
  exact (Real.sqrt_le_iff.mpr (by norm_num))

theorem thresholdSq_integrable [NeZero ℓ] (h : Empirical.Regime P n R) (k : ℕ) :
    Integrable (fun v => thresholdSq P v k) (Empirical.law P n) := by
  have := h.prob
  exact (integrable_sq _ measurable_id (measurable_const (a := (0:ℝ))) P k).add
    (integrable_sq ((Empirical.law P n).prod window) measurable_fst measurable_snd P k).integral_prod_left

/-- Fubini applies because the discrepancy is bounded and jointly
measurable on the finite threshold interval. -/
theorem thresholdSq_mean [NeZero ℓ] (h : Empirical.Regime P n R) (k : ℕ) :
    (∫ v, thresholdSq P v k ∂Empirical.law P n) ≤ 3 * (Empirical.risk R / n / 2^k) := by
  have := h.prob
  have hj : Integrable (Function.uncurry (fun v t => U P v k t ^ 2))
      ((Empirical.law P n).prod window) :=
    integrable_sq _ measurable_fst measurable_snd P k
  have hz : Integrable (fun v => U P v k 0 ^ 2) (Empirical.law P n) :=
    integrable_sq _ measurable_id measurable_const P k
  have hi : Integrable (fun v => ∫ t, U P v k t ^ 2 ∂window) (Empirical.law P n) :=
    hj.integral_prod_left
  have hit : Integrable (fun t => ∫ v, U P v k t ^ 2 ∂Empirical.law P n) window :=
    hj.integral_prod_right
  rw [show (fun v : Vertex n ℓ => thresholdSq P v k) = fun v =>
      U P v k 0 ^ 2 + ∫ t, U P v k t ^ 2 ∂window from rfl,
    integral_add hz hi, integral_integral_swap hj]
  refine (add_le_add (U_variance h k 0)
    (integral_mono hit (integrable_const _) (U_variance h k))).trans ?_
  rw [integral_const, smul_eq_mul]
  have hr := Empirical.risk_pos h.valid.big
  have hb : 0 ≤ Empirical.risk R / n / 2^k := by positivity
  linarith only [mul_le_mul_of_nonneg_right window_bound hb]

/-- Cauchy–Schwarz for the threshold distribution with its extra unit
atom at zero. Its total mass is at most three. -/
theorem thresholdAbs_sq (P : Population ℓ) (v : Vertex n ℓ) (k : ℕ) :
    thresholdAbs P v k ^ 2 ≤ 3 * thresholdSq P v k := by
  let a := thresholdAbs P v k / 3
  have hh (t : ℝ) : 2 * a * |U P v k t| ≤ a^2 + U P v k t^2 := by
    nlinarith only [sq_nonneg (a - |U P v k t|), sq_abs (U P v k t)]
  have hi : Integrable (U P v k) window := U_integrable P v k
  have hs : Integrable (fun t => U P v k t^2) window :=
    integrable_sq window measurable_const measurable_id P k
  have hc := integral_mono (hi.abs.const_mul (2*a)) ((integrable_const (a^2)).add hs) hh
  simp only [Pi.add_apply] at hc
  rw [integral_const_mul, integral_add (integrable_const _) hs, integral_const,
    smul_eq_mul] at hc
  have hd : 2*a * thresholdAbs P v k ≤ 3*a^2 + thresholdSq P v k := by
    rw [thresholdAbs, thresholdSq]
    linarith only [hh 0, hc, mul_le_mul_of_nonneg_right window_bound (sq_nonneg a)]
  unfold a at hd
  linarith only [hd]

end GraphClustering.Pressure.Original
end
