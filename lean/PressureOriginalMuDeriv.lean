module

public import PressureOriginalMuDiff

/-! The derivative formula at every positive h and the right derivative at zero. -/

@[expose] public section
noncomputable section
open Finset Filter Real
open scoped Topology Classical
namespace GraphClustering.Pressure.Original

variable {w c : ℕ → ℝ} {a b h x y D R : ℝ}


theorem response_continuous (c : ℕ → ℝ) (k : ℕ) :
    Continuous (fun h => response c h k) :=
  continuous_iff_continuousAt.mpr (fun h => (deriv_response c k h).continuousAt)

theorem rate_diag (w c : ℕ → ℝ) (a h : ℝ) :
    rate w c a h h = muSlope w c a h := by
  have hn : speedTerm w c a h h = fun k => w k * numerator c h (mu w c a h) k := by
    funext k
    rw [speedTerm,secant_same,numerator,bridge,response,← sq,mul_div_assoc (w k)]
    simp only [mul_assoc]
  have hd : bendTerm w c a h h = fun k => w k * denominator c h (mu w c a h) k := by
    funext k
    rw [bendTerm,denominator,bridge,response,← sq,← sq,div_pow,mul_div_assoc (w k)]
    simp only [mul_assoc]
  rw [rate,hn,hd,muSlope]

namespace Law

variable (H : Law w c a)
include H

theorem bridge_continuous (x : ℝ) (k : ℕ) :
    ContinuousOn (fun y => bridge w c a x y k) (Set.Ici 0) :=
  continuousOn_const.mul (continuousOn_const.add
    (H.mu_continuous.mul (response_continuous c k).continuousOn))

theorem speed_continuous (hx : 0 ≤ x) :
    ContinuousOn (fun y => ∑' k, speedTerm w c a x y k) (Set.Ici 0) := by
  refine continuousOn_tsum ?_ (H.first.mul_right 2) ?_
  · intro k
    exact (continuousOn_const.mul (secant_cont c x k).continuousOn).div
      (H.bridge_continuous x k) (fun y hy => (H.bridge_pos hx hy k).ne')
  · intro k y hy
    rw [Real.norm_eq_abs,abs_of_nonneg (H.speed_nonneg hx hy k)]
    exact H.speed_le hx hy k

theorem bend_continuous (hx : 0 ≤ x) :
    ContinuousOn (fun y => ∑' k, bendTerm w c a x y k) (Set.Ici 0) := by
  refine continuousOn_tsum ?_ (H.mass.summable.mul_right 4) ?_
  · intro k
    exact (continuousOn_const.mul (continuousOn_const.mul
      (response_continuous c k).continuousOn)).div
      (H.bridge_continuous x k) (fun y hy => (H.bridge_pos hx hy k).ne')
  · intro k y hy
    rw [Real.norm_eq_abs,abs_of_nonneg (H.bend_nonneg hx hy k)]
    exact H.bend_le hx hy k

theorem rate_continuous (hx : 0 ≤ x) :
    ContinuousOn (rate w c a x) (Set.Ici 0) :=
  (H.speed_continuous hx).div (continuousOn_const.add (H.bend_continuous hx))
    (fun _ hy => (H.rate_denom hx hy).ne')

/-- Exact differentiation of the stationary solution. Taking the limit of
the regular two-point formula also covers the endpoint at zero. -/
theorem mu_deriv (hh : 0 ≤ h) :
    HasDerivWithinAt (mu w c a) (muSlope w c a h) (Set.Ici 0) h := by
  rw [hasDerivWithinAt_iff_tendsto_slope,← rate_diag]
  have hc := ((H.rate_continuous hh h hh).mono
    (Set.sdiff_subset (t := {h}))).tendsto
  refine hc.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hy' : y ≠ h := hy.2
  rw [slope_def_field,H.increment hh hy.1,mul_div_cancel_right₀ _ (sub_ne_zero.mpr hy')]

theorem mu_derivAt (hh : 0 < h) :
    HasDerivAt (mu w c a) (muSlope w c a h) h :=
  (H.mu_deriv hh.le).hasDerivAt (Ici_mem_nhds hh)

theorem muSlope_lower (hh : 0 ≤ h) (hR : h ≤ R) :
    lowerRate w c a R ≤ muSlope w c a h := by
  rw [← rate_diag]
  exact H.rate_lower hh hh hR hR

theorem muSlope_pos (hh : 0 ≤ h) : 0 < muSlope w c a h :=
  (H.lowerRate_pos h).trans_le (H.muSlope_lower hh le_rfl)

theorem mu_lower (hh : 0 ≤ h) (hR : h ≤ R) : lowerRate w c a R*h ≤ mu w c a h := by
  simpa only [H.mu_zero,sub_zero] using H.slope_lower le_rfl hh hR

theorem mu_upper (hh : 0 ≤ h) : mu w c a h ≤ ((∑' k, w k*k)*2)/a*h := by
  have he := H.increment le_rfl hh
  rw [H.mu_zero,sub_zero,sub_zero] at he
  exact he.trans_le (mul_le_mul_of_nonneg_right (H.rate_le le_rfl hh) hh)

end Law

end GraphClustering.Pressure.Original
end
