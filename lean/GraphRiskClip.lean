module

public import GraphRiskIntegral

/-! The square-integral bound uses clipping on the exceptional event and at large profile distances. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory
open scoped Classical Topology ENNReal NNReal RealInnerProductSpace ProbabilityTheory
namespace GraphClustering.GraphSample

open Inference LocalLaw

variable {Ω : Type} [MeasurableSpace Ω] {δ x : Ω → ℝ} {c C e q v : ℝ}

theorem clip_good {d y : ℝ} (h : |y| ≤ C * (d+e)) :
    y^2 ≤ 4*C^2 * (d^2 + e^2) := by
  calc
    _ ≤ (C*(d+e))^2 := (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) h 2)
    _ = C^2 * (d+e)^2 := mul_pow _ _ _
    _ ≤ C^2 * (4*(d^2 + e^2)) := mul_le_mul_of_nonneg_left
      (by nlinarith [sq_nonneg (d-e)]) (sq_nonneg _)
    _ = _ := by ring

theorem clipped_point (c C e d x : ℝ) (hC : 1 ≤ C) (hc : |c| ≤ 1) (hx : |x| ≤ 1)
    {b : ℝ} (hb : 0 ≤ b) (h : C * (d+e) < |x-c| → 1 ≤ b) :
    (x-c)^2 ≤ 4*C^2 * (min d 1 ^ 2 + e^2 + b) := by
  have hlarge : 1 ≤ min d 1 ^ 2 + e^2 + b → (x-c)^2 ≤ 4*C^2 * (min d 1 ^ 2 + e^2 + b) := by
    intro h1
    have hu := (abs_sub x c).trans (add_le_add hx hc)
    have hy : (x-c)^2 ≤ 4 := by nlinarith [sq_abs (x-c),abs_nonneg (x-c)]
    exact hy.trans ((show 4 ≤ 4*C^2 by nlinarith).trans
      (le_mul_of_one_le_right (by positivity) h1))
  by_cases hd : 1 ≤ d
  · apply hlarge
    rw [min_eq_right hd]
    nlinarith [sq_nonneg e]
  rw [min_eq_left (le_of_not_ge hd)]
  rcases lt_or_ge (C * (d+e)) |x-c| with he | he
  · rw [min_eq_left (le_of_not_ge hd)] at hlarge
    exact hlarge (by nlinarith [h he])
  exact (clip_good he).trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right hb) (by positivity))

theorem clipped_integral (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hδ : Measurable δ) (hn : ∀ w, 0 ≤ δ w)
    (hm : Measurable x) (hc : |c| ≤ 1) (hx : ∀ w, |x w| ≤ 1)
    (hC : 1 ≤ C) (hq : 0 < q) (hv : 0 ≤ v)
    (hE : μ {w | C * (δ w + e) < |x w - c|} ≤ ENNReal.ofReal v)
    (h : ∀ r : ℝ, 0 < r → r ≤ 1 →
      μ {w | r < δ w} ≤ ENNReal.ofReal (C * (1 + log (1/r)) / q)) :
    ∫⁻ w, ENNReal.ofReal ((x w - c)^2) ∂μ ≤
      ENNReal.ofReal (4*C^2 * (4*C/q + e^2 + v)) := by
  let E := {w | C * (δ w + e) < |x w - c|}
  have hE' : MeasurableSet E := measurableSet_lt
    (measurable_const.mul (hδ.add measurable_const))
    (continuous_abs.measurable.comp (hm.sub measurable_const))
  have hpoint (w : Ω) : ENNReal.ofReal ((x w - c)^2) ≤
      ENNReal.ofReal (4*C^2) * (ENNReal.ofReal (min (δ w) 1 ^ 2) + ENNReal.ofReal (e^2) +
        E.indicator (fun _ => 1) w) := by
    by_cases hw : w ∈ E
    · rw [Set.indicator_of_mem hw,← ENNReal.ofReal_one,
        ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
        ← ENNReal.ofReal_add (by positivity) zero_le_one,
        ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal
        (clipped_point c C e (δ w) (x w) hC hc (hx w) zero_le_one (fun _ => le_rfl))
    rw [Set.indicator_of_notMem hw,← ENNReal.ofReal_zero,
      ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
      ← ENNReal.ofReal_add (by positivity) (le_refl 0),
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal
      (clipped_point c C e (δ w) (x w) hC hc (hx w) le_rfl (fun he => (hw he).elim))
  have hC' : 0 ≤ C := zero_le_one.trans hC
  refine (lintegral_mono (μ := μ) hpoint).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_add_right _ (measurable_const.indicator hE'),lintegral_indicator hE',
    setLIntegral_const,one_mul,lintegral_add_right _ measurable_const,
    lintegral_const,measure_univ,mul_one,ENNReal.ofReal_mul (show 0 ≤ 4*C^2 by positivity),
    ENNReal.ofReal_add (by positivity) hv, ENNReal.ofReal_add (by positivity) (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (add_le_add_left (integrated_tail μ hδ hn hC' hq h) _) hE) bot_le

end GraphClustering.GraphSample
end
