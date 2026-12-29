module

public import PressureOriginalMeshBase
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Local integration of the pairing exponent near its stationary point. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Topology Classical
namespace GraphClustering.PairCount.Original

variable {I : Type} [Fintype I] {l m n : ℕ}
variable {ρ z δ ω h h₀ L : ℝ}

theorem G_deriv2 (hr : 0 < ρ) (m : ℕ) (g : I → Color) (h : ℝ) :
    HasDerivAt (deriv (G ρ m g))
      (-(2*(m:ℝ)) * ((1+ρ) * (ρ - tanh h^2) / (ρ+tanh h^2)^2) / cosh h^2) h := by
  have ht := tanh_deriv h
  have he : deriv (G ρ m g) = fun u =>
      (∑ i, spin (g i)) - 2 * (m:ℝ) * ((1+ρ)*tanh u / (ρ+tanh u^2)) :=
    funext fun u => (G_deriv hr m g u).deriv
  rw [he]
  have hd := (ht.const_mul (1+ρ)).fun_div ((ht.fun_pow 2).const_add ρ)
    (by dsimp; positivity)
  convert (hd.const_mul (2*(m:ℝ))).const_sub (∑ i, spin (g i)) using 1
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
  ring

theorem curvature (hd : 0 < δ) (hr : δ ≤ ρ) (hr' : ρ ≤ 1)
    (hm : 2*m = l) (g : I → Color) (h : ℝ) :
    |deriv (deriv (G ρ m g)) h| ≤ (l:ℝ) * (2/δ) := by
  have hp := hd.trans_le hr
  have hc : 1 ≤ cosh h^2 := by rw [Real.cosh_sq]; linarith [sq_nonneg (sinh h)]
  have hv : |ρ - tanh h^2| ≤ ρ + tanh h^2 := by
    rw [abs_le]
    constructor <;> linarith [sq_nonneg (tanh h)]
  have hm' : 2 * (m:ℝ) = l := by exact_mod_cast hm
  have hb : (1+ρ) * |ρ - tanh h^2| / (ρ+tanh h^2)^2 ≤ 2/δ := by
    calc
      _ ≤ 2 * (ρ + tanh h^2) / (ρ+tanh h^2)^2 := by gcongr; linarith
      _ = 2 / (ρ + tanh h^2) := by field_simp
      _ ≤ 2 / δ := by gcongr; linarith [sq_nonneg (tanh h)]
  rw [(G_deriv2 hp m g h).deriv,abs_div,abs_mul,abs_neg,hm',abs_of_nonneg (Nat.cast_nonneg _),
    abs_div,abs_mul,abs_of_pos (by positivity : 0 < 1 + ρ),abs_of_nonneg (sq_nonneg (ρ+tanh h^2)),
    abs_of_nonneg (sq_nonneg (cosh h))]
  exact (div_le_self (by positivity) hc).trans (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _))

private theorem mv_bound {f : ℝ → ℝ} {a b C : ℝ}
    (hf : Differentiable ℝ f) (h : ∀ t, t ∈ Set.uIcc a b → |deriv f t| ≤ C) :
    |f b - f a| ≤ C * |b - a| := by
  wlog hab : a < b generalizing a b
  · rcases (not_lt.mp hab).eq_or_lt with rfl | h'
    · simp
    rw [abs_sub_comm,abs_sub_comm b]
    exact this (by simpa only [Set.uIcc_comm b a] using h) h'
  obtain ⟨t,ht,hd⟩ := exists_hasDerivAt_eq_slope f (deriv f) hab
    hf.continuous.continuousOn (fun u _ => (hf u).hasDerivAt)
  rw [← (eq_div_iff (sub_pos.mpr hab).ne').mp hd,abs_mul]
  exact mul_le_mul_of_nonneg_right (h t (by
    rw [Set.uIcc_of_le hab.le]; exact Set.Ioo_subset_Icc_self ht)) (abs_nonneg _)

/-- Loss over a distance from the peak, uniformly over all sign configurations. -/
theorem quadratic_loss (hd : 0 < δ) (hr : δ ≤ ρ) (hr' : ρ ≤ 1-δ)
    (hl : 0 < l) (hm : 2*m = l) (g : I → Color)
    (hc : Center ρ (avg (emp l (hist g)) spin) z) (h : ℝ) :
    G ρ m g (artanh z) - G ρ m g h ≤ (l:ℝ) * (2/δ) * |h-artanh z|^2 := by
  have hp := hd.trans_le hr
  have hf : Differentiable ℝ (G ρ m g) := fun u => (G_deriv hp m g u).differentiableAt
  have hf' : Differentiable ℝ (deriv (G ρ m g)) := fun u => (G_deriv2 hp m g u).differentiableAt
  have hs := (center_stationary hp (by linarith) hl hm g hc).deriv
  have hv (t : ℝ) (ht : t ∈ Set.uIcc (artanh z) h) :
      |deriv (G ρ m g) t| ≤ (l:ℝ) * (2/δ) * |h-artanh z| := by
    have hu := mv_bound (a := artanh z) (b := t) hf'
      (fun u _ => curvature hd hr (by linarith) hm g u)
    rw [hs,sub_zero] at hu
    refine hu.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rcases Set.mem_uIcc.mp ht with ht|ht
    · rw [abs_of_nonneg (sub_nonneg.mpr ht.1),abs_of_nonneg (sub_nonneg.mpr (ht.1.trans ht.2))]
      linarith [ht.2]
    · rw [abs_of_nonpos (sub_nonpos.mpr ht.2),abs_of_nonpos (sub_nonpos.mpr (ht.1.trans ht.2))]
      linarith [ht.1]
  refine (le_abs_self _).trans ?_
  rw [abs_sub_comm,sq,← mul_assoc]
  exact mv_bound hf hv

/-- The full interval [u−n^(-1/2),u+n^(-1/2)] lies in [-h₀,h₀]. -/
private theorem integrate_peak {f : ℝ → ℝ} {u B : ℝ} (hf : Continuous f)
    (hn : 0 < n) (hr : 1/√n ≤ h₀/2) (hu : |u| ≤ h₀/2)
    (h : ∀ x, |x-u| ≤ 1/√n → f u - f x ≤ B) :
    exp (f u) ≤ exp B / 2 * √n * ∫ x in Set.Icc (-h₀) h₀, exp (f x) := by
  have hr' : 0 < 1/√n := by positivity
  let a := u-1/√n
  let b := u+1/√n
  have hab : a ≤ b := by unfold a b; linarith
  have sub : Set.Icc a b ⊆ Set.Icc (-h₀) h₀ := by
    obtain ⟨hu₁,hu₂⟩ := abs_le.mp hu
    exact Set.Icc_subset_Icc (by unfold a; linarith) (by unfold b; linarith)
  have hi : (∫ _ : ℝ in Set.Icc a b, exp (f u - B)) ≤
      ∫ x in Set.Icc (-h₀) h₀, exp (f x) := by
    refine le_trans (b := ∫ x in Set.Icc a b, exp (f x)) ?_ ?_
    · apply setIntegral_mono_on (integrableOn_const measure_Icc_lt_top.ne)
        (Real.continuous_exp.comp hf).integrableOn_Icc measurableSet_Icc
      intro x hx
      change u-1/√n ≤ x ∧ x ≤ u+1/√n at hx
      exact exp_le_exp.mpr (by linarith only [h x (abs_le.mpr
        ⟨by linarith only [hx.1],by linarith only [hx.2]⟩)])
    · exact setIntegral_mono_set (Real.continuous_exp.comp hf).integrableOn_Icc
        (Eventually.of_forall fun _ => (exp_pos _).le) (Eventually.of_forall fun _ hx => sub hx)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hi (by positivity))
  rw [setIntegral_const,volume_real_Icc_of_le hab,smul_eq_mul,exp_sub]
  unfold a b
  apply le_of_eq
  field_simp
  ring

def meshConstant (δ L : ℝ) := exp (L * (2/δ)) / 2

/-- Formula lik:mesh. The choice ω₀ = tanh(h₀/2) works for the whole range
δ ≤ ρ ≤ 1−δ. Neither the range of integration nor the constant depends on the signs. -/
theorem mesh (hn : 0 < n) (hradius : 1/√n ≤ h₀/2)
    (hd : 0 < δ) (hr : δ ≤ ρ) (hr' : ρ ≤ 1-δ)
    (hl : 0 < l) (hL : (l:ℝ) ≤ L*n) (hm : 2*m = l) (g : I → Color)
    (hc : Center ρ (avg (emp l (hist g)) spin) z)
    (hω : |avg (emp l (hist g)) spin| ≤ tanh (h₀/2)) :
    exp (G ρ m g (artanh z)) ≤ meshConstant δ L * √n *
      ∫ h in Set.Icc (-h₀) h₀, exp (G ρ m g h) := by
  have hp := hd.trans_le hr
  apply integrate_peak (continuous_G hp m g) hn hradius (center_small hp (by linarith) hc hω)
  intro x hx
  refine (quadratic_loss hd hr hr' hl hm g hc x).trans ?_
  calc
    _ ≤ (L*n) * (2/δ) * (1/√n)^2 := by
      have : 0 ≤ L := nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans hL) (by positivity)
      gcongr
    _ = L * (2/δ) := by
      rw [div_pow,Real.sq_sqrt (by positivity)]
      field_simp

theorem radius_eventually (hh : 0 < h₀) :
    ∀ᶠ n : ℕ in atTop, 0 < n ∧ 1/√n ≤ h₀/2 := by
  have ht := (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  filter_upwards [eventually_gt_atTop 0,
    ht.eventually (eventually_ge_atTop (2/h₀))] with n hn hh'
  refine ⟨hn,?_⟩
  change 2/h₀ ≤ √n at hh'
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  rw [div_le_iff₀ hh] at hh'
  linarith

end GraphClustering.PairCount.Original
end
