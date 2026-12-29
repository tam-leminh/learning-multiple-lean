module

public import PressureOriginalMu
public import Mathlib.Analysis.Calculus.DSlope

/-! An exact two-point formula for the stationary solution, regular at coincident arguments. -/

@[expose] public section
noncomputable section
open Finset Filter Real
open scoped Topology Classical
namespace GraphClustering.Pressure.Original

variable {w c : ℕ → ℝ} {a b h x y D R : ℝ}


def secant (c : ℕ → ℝ) (x y : ℝ) (k : ℕ) :=
  dslope (fun h => response c h k) x y

def bridge (w c : ℕ → ℝ) (a x y : ℝ) (k : ℕ) :=
  (1 + mu w c a x*response c x k)*(1 + mu w c a y*response c y k)

def speedTerm (w c : ℕ → ℝ) (a x y : ℝ) (k : ℕ) :=
  w k * secant c x y k / bridge w c a x y k

def bendTerm (w c : ℕ → ℝ) (a x y : ℝ) (k : ℕ) :=
  w k * (response c x k * response c y k) / bridge w c a x y k

def rate (w c : ℕ → ℝ) (a x y : ℝ) :=
  (∑' k, speedTerm w c a x y k) / (a + ∑' k, bendTerm w c a x y k)

theorem divided_identity (u v r s p : ℝ) (hx : 0 < 1+u*r) (hy : 0 < 1+v*s) :
    p*(s/(1+v*s)) - p*(r/(1+u*r)) + (v-u)*(p*(r*s)/((1+u*r)*(1+v*s))) =
      p*(s-r)/((1+u*r)*(1+v*s)) := by
  rw [← mul_div_assoc,← mul_div_assoc p r,← mul_div_assoc (v-u),
    div_sub_div _ _ hy.ne' hx.ne',mul_comm (1+v*s) (1+u*r),
    ← add_div]
  congr 1
  ring

theorem secant_same (c : ℕ → ℝ) (x : ℝ) (k : ℕ) :
    secant c x x k = c k*k/cosh (k*x)^2 := by
  rw [secant,dslope_same,(deriv_response c k x).deriv]

theorem secant_point (c : ℕ → ℝ) (k : ℕ) (x y : ℝ) :
    ∃ z ∈ Set.Icc (min x y) (max x y), secant c x y k = c k*k/cosh (k*z)^2 := by
  wlog h : x ≤ y generalizing x y
  · have hy := lt_of_not_ge h
    obtain ⟨z,hz,he⟩ := this y x hy.le
    refine ⟨z,by rwa [min_comm,max_comm],?_⟩
    rw [← he,secant,secant,dslope_of_ne _ hy.ne,dslope_of_ne _ hy.ne',slope_comm]
  rw [min_eq_left h,max_eq_right h]
  rcases h.eq_or_lt with h|h
  · subst y
    exact ⟨x,⟨le_rfl,le_rfl⟩,secant_same ..⟩
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope (fun h => response c h k)
    (fun h => c k*k/cosh (k*h)^2) h
    (fun u _ => (deriv_response c k u).continuousAt.continuousWithinAt)
    (fun u _ => deriv_response c k u)
  exact ⟨z,⟨hz.1.le,hz.2.le⟩,by rw [secant,dslope_of_ne _ h.ne',slope_def_field,he]⟩

theorem secant_cont (c : ℕ → ℝ) (x : ℝ) (k : ℕ) :
    Continuous (fun y => secant c x y k) := by
  rw [continuous_iff_continuousAt]
  intro y
  change ContinuousAt (dslope (fun h => response c h k) x) y
  by_cases h : y = x
  · subst y
    exact continuousAt_dslope_same.mpr (deriv_response c k x).differentiableAt
  exact (continuousAt_dslope_of_ne h).mpr (deriv_response c k y).continuousAt

theorem cosh_sq_le (hx : 0 ≤ x) (hxy : x ≤ y) : cosh x ^ 2 ≤ cosh y ^ 2 := by
  have hs : 0 ≤ sinh x := by
    rw [Real.sinh_eq]
    exact div_nonneg (sub_nonneg.mpr (exp_le_exp.mpr (by linarith))) (by norm_num)
  have hm : sinh x ≤ sinh y := by
    rw [Real.sinh_eq,Real.sinh_eq]
    exact div_le_div_of_nonneg_right
      (sub_le_sub (exp_le_exp.mpr hxy) (exp_le_exp.mpr (neg_le_neg hxy))) (by norm_num)
  rw [Real.cosh_sq,Real.cosh_sq]
  exact add_le_add (pow_le_pow_left₀ hs hm 2) le_rfl

namespace Law

variable (H : Law w c a)
include H

theorem secant_bounds (x y : ℝ) (k : ℕ) :
    0 ≤ secant c x y k ∧ secant c x y k ≤ 2*k := by
  obtain ⟨z,_,he⟩ := secant_point c k x y
  rw [he]
  have hn := H.signal k
  have hs : 1 ≤ cosh (k*z)^2 := by
    rw [Real.cosh_sq]
    exact le_add_of_nonneg_left (sq_nonneg _)
  exact ⟨by positivity,(div_le_self (by positivity) hs).trans
    (mul_le_mul_of_nonneg_right (H.bounded k) (by positivity))⟩

theorem one_secant (hx : 0 ≤ x) (hy : 0 ≤ y) (hx' : x ≤ R) (hy' : y ≤ R) :
    c 1 / cosh R^2 ≤ secant c x y 1 := by
  obtain ⟨z,hz,he⟩ := secant_point c 1 x y
  rw [he,Nat.cast_one,one_mul,mul_one]
  exact div_le_div_of_nonneg_left H.one.le (pow_pos (cosh_pos _) 2)
    (cosh_sq_le ((le_min hx hy).trans hz.1) (hz.2.trans (max_le hx' hy')))

theorem bridge_one (hx : 0 ≤ x) (hy : 0 ≤ y) (k : ℕ) : 1 ≤ bridge w c a x y k := by
  have he {z : ℝ} (hz : 0 ≤ z) : 1 ≤ 1 + mu w c a z*response c z k :=
    le_add_of_nonneg_right (mul_nonneg (H.mu_nonneg hz) (H.response_nonneg hz k))
  exact one_le_mul_of_one_le_of_one_le (he hx) (he hy)

theorem bridge_pos (hx : 0 ≤ x) (hy : 0 ≤ y) (k : ℕ) : 0 < bridge w c a x y k :=
  zero_lt_one.trans_le (H.bridge_one hx hy k)

theorem bridge_le (hx : 0 ≤ x) (hy : 0 ≤ y) (k : ℕ) :
    bridge w c a x y k ≤ (1+4/a)^2 := by
  have ha := H.coeff
  have he {z : ℝ} (hz : 0 ≤ z) : 1 + mu w c a z*response c z k ≤ 1+4/a := by
    refine add_le_add le_rfl ?_
    have hh := mul_le_mul (H.mu_le hz) (H.response_le k z)
      (H.response_nonneg hz k) (by positivity)
    exact hh.trans_eq (by ring)
  rw [sq]
  exact mul_le_mul (he hx) (he hy) (H.denom_pos hy (H.mu_nonneg hy) k).le (by positivity)

theorem speed_nonneg (hx : 0 ≤ x) (hy : 0 ≤ y) (k : ℕ) :
    0 ≤ speedTerm w c a x y k :=
  div_nonneg (mul_nonneg (H.nonneg k) (H.secant_bounds x y k).1) (H.bridge_pos hx hy k).le

theorem bend_nonneg (hx : 0 ≤ x) (hy : 0 ≤ y) (k : ℕ) :
    0 ≤ bendTerm w c a x y k :=
  div_nonneg (mul_nonneg (H.nonneg k) (mul_nonneg (H.response_nonneg hx k)
    (H.response_nonneg hy k))) (H.bridge_pos hx hy k).le

theorem speed_le (hx : 0 ≤ x) (hy : 0 ≤ y) (k : ℕ) :
    speedTerm w c a x y k ≤ w k*k*2 := by
  have h := H.secant_bounds x y k
  refine (div_le_self (mul_nonneg (H.nonneg k) h.1) (H.bridge_one hx hy k)).trans ?_
  rw [mul_assoc,mul_comm (k:ℝ)]
  exact mul_le_mul_of_nonneg_left h.2 (H.nonneg _)

theorem bend_le (hx : 0 ≤ x) (hy : 0 ≤ y) (k : ℕ) :
    bendTerm w c a x y k ≤ w k*4 := by
  have h := mul_nonneg (H.response_nonneg hx k) (H.response_nonneg hy k)
  refine (div_le_self (mul_nonneg (H.nonneg k) h) (H.bridge_one hx hy k)).trans ?_
  exact mul_le_mul_of_nonneg_left ((mul_le_mul (H.response_le k x) (H.response_le k y)
    (H.response_nonneg hy k) (by norm_num)).trans_eq (by norm_num)) (H.nonneg k)

theorem speed_sum (hx : 0 ≤ x) (hy : 0 ≤ y) : Summable (speedTerm w c a x y) :=
  Summable.of_nonneg_of_le (H.speed_nonneg hx hy) (H.speed_le hx hy) (H.first.mul_right 2)

theorem bend_sum (hx : 0 ≤ x) (hy : 0 ≤ y) : Summable (bendTerm w c a x y) :=
  Summable.of_nonneg_of_le (H.bend_nonneg hx hy) (H.bend_le hx hy) (H.mass.summable.mul_right 4)

theorem rate_denom (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 < a + ∑' k, bendTerm w c a x y k :=
  add_pos_of_pos_of_nonneg H.coeff (tsum_nonneg (H.bend_nonneg hx hy))

theorem increment (hx : 0 ≤ x) (hy : 0 ≤ y) :
    mu w c a y - mu w c a x = rate w c a x y * (y-x) := by
  have h1 := ((H.score_sum hy (H.mu_nonneg hy)).sub
    (H.score_sum hx (H.mu_nonneg hx))).add
      ((H.bend_sum hx hy).hasSum.mul_left (mu w c a y - mu w c a x))
  have h2 := (H.speed_sum hx hy).hasSum.mul_left (y-x)
  have he : score w c y (mu w c a y) - score w c x (mu w c a x) +
      (mu w c a y - mu w c a x) * (∑' k, bendTerm w c a x y k) =
      (y-x) * (∑' k, speedTerm w c a x y k) := by
    refine h1.unique (h2.congr_fun fun k => ?_)
    have hd : (y-x)*secant c x y k = response c y k - response c x k :=
      sub_smul_dslope (fun h => response c h k) x y
    have hdx := H.denom_pos hx (H.mu_nonneg hx) k
    have hdy := H.denom_pos hy (H.mu_nonneg hy) k
    unfold speedTerm bendTerm bridge
    rw [← mul_div_assoc (y-x),mul_left_comm (y-x),hd]
    exact divided_identity _ _ _ _ _ hdx hdy
  rw [← (H.mu_spec hy).2,← (H.mu_spec hx).2] at he
  rw [rate,div_mul_eq_mul_div,eq_div_iff (H.rate_denom hx hy).ne']
  linarith only [he]

theorem rate_nonneg (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ rate w c a x y :=
  div_nonneg (tsum_nonneg (H.speed_nonneg hx hy)) (H.rate_denom hx hy).le

theorem rate_le (hx : 0 ≤ x) (hy : 0 ≤ y) :
    rate w c a x y ≤ ((∑' k, w k*k)*2)/a := by
  have h1 := hasSum_le (H.speed_le hx hy) (H.speed_sum hx hy).hasSum (H.first.hasSum.mul_right 2)
  exact div_le_div₀ ((tsum_nonneg (H.speed_nonneg hx hy)).trans h1) h1 H.coeff
    (le_add_of_nonneg_right (tsum_nonneg (H.bend_nonneg hx hy)))

theorem rate_lower (hx : 0 ≤ x) (hy : 0 ≤ y) (hx' : x ≤ R) (hy' : y ≤ R) :
    lowerRate w c a R ≤ rate w c a x y := by
  have hc := H.one
  have hw := H.pos
  have hn : w 1*c 1/cosh R^2/(1+4/a)^2 ≤ ∑' k, speedTerm w c a x y k := by
    refine le_trans ?_ ((H.speed_sum hx hy).le_tsum 1 (fun k _ => H.speed_nonneg hx hy k))
    rw [speedTerm,mul_div_assoc (w 1)]
    refine div_le_div₀ (mul_nonneg hw.le (H.secant_bounds x y 1).1)
      (mul_le_mul_of_nonneg_left (H.one_secant hx hy hx' hy') hw.le)
      (H.bridge_pos hx hy 1) (H.bridge_le hx hy 1)
  have hd : (∑' k, bendTerm w c a x y k) ≤ 4 := by
    simpa only [one_mul] using hasSum_le (H.bend_le hx hy) (H.bend_sum hx hy).hasSum
      (H.mass.mul_right 4)
  exact div_le_div₀ (tsum_nonneg (H.speed_nonneg hx hy)) hn (H.rate_denom hx hy)
    (add_le_add le_rfl hd)

theorem slope_lower (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ R) :
    lowerRate w c a R * (y-x) ≤ mu w c a y - mu w c a x := by
  rw [H.increment hx (hx.trans hxy)]
  exact mul_le_mul_of_nonneg_right (H.rate_lower hx (hx.trans hxy) (hxy.trans hy) hy)
    (sub_nonneg.mpr hxy)

theorem mu_continuous : ContinuousOn (mu w c a) (Set.Ici 0) := by
  intro x hx
  let B := ((∑' k, w k*k)*2)/a
  have hb : 0 ≤ B := (H.rate_nonneg hx hx).trans (H.rate_le hx hx)
  apply Metric.continuousWithinAt_iff.mpr
  intro ε he
  refine ⟨ε/(B+1),by positivity,?_⟩
  intro y hy hyx
  rw [Real.dist_eq,H.increment hx hy,abs_mul,abs_of_nonneg (H.rate_nonneg hx hy)]
  rw [Real.dist_eq,lt_div_iff₀ (by positivity)] at hyx
  rw [mul_comm]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    ((H.rate_le hx hy).trans (le_add_of_nonneg_right zero_le_one)) (abs_nonneg _)) hyx

end Law

end GraphClustering.Pressure.Original
end
