module

public import PairEstimate
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-! The pairing exponent in the real field coordinate of the angular bound. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset Filter Real
open scoped Topology Classical
namespace GraphClustering.PairCount.Original

variable {I : Type} [Fintype I] {l m n : ℕ}
variable {ρ z δ ω h : ℝ}

/-- The manuscript's G, with one color at each of the 2m half-edges. -/
def G (ρ : ℝ) (m : ℕ) (g : I → Color) (h : ℝ) :=
  h * (∑ i, spin (g i)) - m * log (1 + (1 + ρ⁻¹) * sinh h ^ 2)

theorem log_factor (h : ℝ) (i : Color) :
    log (factor (tanh h) i) = h * spin i - log (cosh h) := by
  have hf : factor (tanh h) i = exp (h * spin i) / cosh h := by
    rw [factor,tanh_eq_sinh_div_cosh]
    have hc := cosh_pos h
    rcases sq_eq_one_iff.mp (spin_sq i) with hi | hi
    · rw [hi,mul_one,mul_one,← Real.cosh_add_sinh]
      field_simp
    · rw [hi,mul_neg_one,mul_neg_one,← Real.cosh_sub_sinh]
      field_simp
      ring
  rw [hf,Real.log_div (exp_pos _).ne' (cosh_pos _).ne',log_exp]

theorem penalty_tanh (hr : 0 < ρ) (h : ℝ) :
    cosh h ^ 2 * penalty ρ (tanh h) = 1 + (1 + ρ⁻¹) * sinh h ^ 2 := by
  rw [penalty,tanh_eq_sinh_div_cosh]
  have hc := cosh_pos h
  field_simp
  rw [Real.cosh_sq]
  ring

theorem value_tanh (hr : 0 < ρ) (hm : 2*m = l) (hI : Fintype.card I = l)
    (g : I → Color) (h : ℝ) :
    value ρ m g (tanh h) = G ρ m g h := by
  have hp : 0 < penalty ρ (tanh h) := by unfold penalty; positivity
  have hm' : (l : ℝ) = 2 * (m : ℝ) := by exact_mod_cast hm.symm
  simp only [value,G,log_factor,sum_sub_distrib,← mul_sum,sum_const,card_univ,hI,
    nsmul_eq_mul,hm',← penalty_tanh hr,Real.log_mul (pow_ne_zero 2 (cosh_pos _).ne') hp.ne',
    Real.log_pow,Nat.cast_ofNat]
  ring

private theorem sinh_deriv (h : ℝ) : HasDerivAt sinh (cosh h) h := by
  rw [show sinh = fun x => (exp x - exp (-x)) / 2 from funext Real.sinh_eq, Real.cosh_eq]
  simpa using ((Real.hasDerivAt_exp h).sub (hasDerivAt_id' h).neg.exp).div_const 2

private theorem cosh_deriv (h : ℝ) : HasDerivAt cosh (sinh h) h := by
  rw [show cosh = fun x => (exp x + exp (-x)) / 2 from funext Real.cosh_eq, Real.sinh_eq]
  simpa [sub_eq_add_neg] using
    ((Real.hasDerivAt_exp h).add (hasDerivAt_id' h).neg.exp).div_const 2

theorem tanh_deriv (h : ℝ) : HasDerivAt tanh (1 / cosh h ^ 2) h := by
  rw [show tanh = fun x => sinh x / cosh x from funext Real.tanh_eq_sinh_div_cosh]
  simpa only [← sq,Real.cosh_sq_sub_sinh_sq] using
    (sinh_deriv h).fun_div (cosh_deriv h) (cosh_pos h).ne'

theorem tanh_lipschitz (x y : ℝ) : |tanh x - tanh y| ≤ |x - y| := by
  wlog h : y < x generalizing x y
  · rcases (not_lt.mp h).eq_or_lt with rfl | h'
    · simp
    rw [abs_sub_comm,abs_sub_comm x]
    exact this y x h'
  obtain ⟨t,_,ht⟩ := exists_hasDerivAt_eq_slope tanh (fun u => 1 / cosh u ^ 2) h
    (fun u _ => (tanh_deriv u).continuousAt.continuousWithinAt)
    (fun u _ => tanh_deriv u)
  have h₁ : 0 ≤ 1 / cosh t ^ 2 := by positivity
  have h₂ : 1 / cosh t ^ 2 ≤ 1 := by
    rw [Real.cosh_sq]
    exact div_le_one_of_le₀ (by nlinarith [sq_nonneg (sinh t)]) (by positivity)
  rw [← (eq_div_iff (sub_pos.mpr h).ne').mp ht,abs_mul,abs_of_nonneg h₁]
  exact mul_le_of_le_one_left (abs_nonneg _) h₂

theorem abs_tanh_le (h : ℝ) : |tanh h| ≤ |h| := by simpa using tanh_lipschitz h 0

theorem continuous_G (hr : 0 < ρ) (m : ℕ) (g : I → Color) : Continuous (G ρ m g) := by
  have hs : Continuous sinh := continuous_iff_continuousAt.mpr fun x => (sinh_deriv x).continuousAt
  unfold G
  exact (continuous_id.mul continuous_const).sub (continuous_const.mul
    ((continuous_const.add (continuous_const.mul (hs.pow 2))).log
      (fun x => (show 0 < 1 + (1 + ρ⁻¹) * sinh x ^ 2 by positivity).ne')))

/-- The stationary equation in the coordinate z = tanh h. -/
theorem G_deriv (hr : 0 < ρ) (m : ℕ) (g : I → Color) (h : ℝ) :
    HasDerivAt (G ρ m g)
      ((∑ i, spin (g i)) - 2 * (m:ℝ) * ((1+ρ)*tanh h / (ρ+tanh h^2))) h := by
  have hd := ((((sinh_deriv h).fun_pow 2).const_mul (1+ρ⁻¹)).const_add 1).log
    (show 0 < 1+(1+ρ⁻¹)*sinh h^2 by positivity).ne'
  convert (hasDerivAt_mul_const (∑ i, spin (g i))).sub (hd.const_mul (m : ℝ)) using 1
  · rfl
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
  rw [← penalty_tanh hr,tanh_eq_sinh_div_cosh,penalty]
  have hc := cosh_pos h
  field_simp
  ring

theorem center_stationary (hr : 0 < ρ) (hr' : ρ < 1) (hl : 0 < l) (hm : 2*m = l)
    (g : I → Color) (hc : Center ρ (avg (emp l (hist g)) spin) z) :
    HasDerivAt (G ρ m g) 0 (artanh z) := by
  have hz := abs_lt.mp (hc.1.trans_lt hr')
  have he : (∑ i, spin (g i)) / l = (1+ρ)*z/(ρ+z^2) := by
    rw [← avg_emp]
    exact (eq_div_iff (by positivity)).mpr hc.2
  have hm' : 2 * (m:ℝ) = l := by exact_mod_cast hm
  have hd := G_deriv hr m g (artanh z)
  rw [Real.tanh_artanh hz,hm',← he,mul_div_cancel₀ _ (by positivity : (l:ℝ) ≠ 0),
    sub_self] at hd
  exact hd

theorem center_le_overlap (hr : 0 < ρ) (hr' : ρ < 1)
    (hc : Center ρ ω z) : |z| ≤ |ω| := by
  have he : |ω| * (ρ+z^2) = (1+ρ)*|z| := by
    simpa only [abs_mul,abs_of_pos (by positivity : (0:ℝ) < ρ + z^2),
      abs_of_pos (by positivity : (0:ℝ) < 1 + ρ)] using congrArg (abs : ℝ → ℝ) hc.2
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 1+ρ)
  rw [← he,mul_comm (1+ρ)]
  exact mul_le_mul_of_nonneg_left (by
    nlinarith [sq_abs z,abs_nonneg z,hc.1]) (abs_nonneg _)

theorem center_small (hr : 0 < ρ) (hr' : ρ < 1)
    (hc : Center ρ ω z) (hω : |ω| ≤ tanh h) : |artanh z| ≤ h := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp ((center_le_overlap hr hr' hc).trans hω)
  rw [← Real.tanh_neg] at h₁
  exact abs_le.mpr ⟨by simpa only [artanh_tanh] using
    (Real.artanh_le_artanh (Real.neg_one_lt_tanh _) (abs_lt.mp (hc.1.trans_lt hr')).2 h₁),
    by simpa only [artanh_tanh] using
      (Real.artanh_le_artanh (abs_lt.mp (hc.1.trans_lt hr')).1 (Real.tanh_lt_one _) h₂)⟩

theorem tanh_pos (hh : 0 < h) : 0 < tanh h := by
  rw [Real.tanh_eq]
  exact div_pos (sub_pos.mpr (exp_lt_exp.mpr (by linarith))) (by positivity)

end GraphClustering.PairCount.Original
end
