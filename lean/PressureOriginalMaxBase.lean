module

public import PressureAverage
public import PressureOriginalMuBase
public import PressureOriginalMeshBase

/-! The derivative bound for each degree is the supporting-line inequality
for Jensen's inequality at t/ρ. Integrate before summing over the degrees. -/

@[expose] public section
noncomputable section
open Finset Filter Real GraphClustering.PairCount
open scoped Topology Classical
namespace GraphClustering.Pressure.Original

variable {w c : ℕ → ℝ} {D ρ a h g J β y x s t : ℝ}

/-- The upper pressure called P in Step 5. -/
def P (w c : ℕ → ℝ) (D ρ a h β : ℝ) : ℝ :=
  (∑' k, w k * log (cosh (k*h) + β*c k*sinh (k*h))) -
    D/2*log (1+(1+ρ⁻¹)*sinh h^2) - a/2*β^2

/-- A linear majorant for 1 on [x,y] controls the contribution of the
loading to the Jensen tangent. Two different choices will give the
quadratic increment estimate and strict decrease. -/
theorem degree_increment (hr : 0 < ρ) (hx : 0 ≤ x) (hxy : x ≤ y)
    (hb : 0 ≤ β) (ht : 0 ≤ t) (hst : 1 ≤ s*x + t) (hs : 0 ≤ s)
    (k : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    energy ρ z k y β - energy ρ z k x β ≤
      (k:ℝ)*(k-1-1/ρ)*(u ρ y-u ρ x) +
      k*z*β*(s*(u ρ y-u ρ x)+t*(y-x)) := by
  cases k with
  | zero => norm_num [energy,poly,evenP,oddP]
  | succ k =>
    let v := fun b => ((k:ℝ)+1)*(k-1/ρ)*u ρ b +
      ((k:ℝ)+1)*z*β*(s*u ρ b + t*b)
    have hi : v x - energy ρ z (k+1) x β ≤ v y - energy ρ z (k+1) y β := by
      apply compare_curve (F := fun b => v b - energy ρ z (k+1) b β) hxy
      intro b h
      have hp := hx.trans h.1
      have hd := deriv_u hr b
      have hv := (hd.const_mul (((k:ℝ)+1)*(k-1/ρ))).add
        (((hd.const_mul s).add ((hasDerivAt_id' b).const_mul t)).const_mul (((k:ℝ)+1)*z*β))
      obtain ⟨r,hd',hdr⟩ := energy_slope k hr hp hz hb (hasDerivAt_const b β) le_rfl
      refine ⟨_,hv.sub hd',sub_nonneg.mpr (hdr.trans ?_)⟩
      have hm : 1 ≤ (penalty ρ b)^2 := one_le_pow₀
        (by unfold penalty; exact le_add_of_nonneg_right (by positivity))
      have he : 1 ≤ s*b + t*(penalty ρ b)^2 :=
        hst.trans (add_le_add (mul_le_mul_of_nonneg_left h.1 hs) (le_mul_of_one_le_right ht hm))
      have hq := mul_le_mul_of_nonneg_left he
        (show 0 ≤ β*z*ρ by positivity)
      have hn := penalty_pos hr b
      simp only [zero_mul, add_zero]
      field_simp
      linarith only [hq]
    simp only [Nat.cast_succ]
    unfold v at hi
    linarith only [hi]

theorem u_lt (hr : 0 < ρ) (hx : 0 ≤ x) (hxy : x < y) : u ρ x < u ρ y := by
  have hy := hx.trans_lt hxy
  unfold u penalty
  field_simp
  linarith only [mul_lt_mul_of_pos_left (show x^2 < y^2 by nlinarith) hr]

private theorem root_pos (hh : 0 ≤ h) : 0 ≤ sinh h := by
  rw [Real.sinh_eq]
  exact div_nonneg (sub_nonneg.mpr (exp_le_exp.mpr (by linarith))) (by norm_num)

private theorem tilt_pos (hh : 0 ≤ h) (hb : 0 ≤ β) :
    1 ≤ cosh h + β*sinh h := by
  have hh' : 1 ≤ cosh h := by nlinarith [cosh_pos h, Real.cosh_sq h, sq_nonneg (sinh h)]
  exact hh'.trans (le_add_of_nonneg_right (mul_nonneg hb (root_pos hh)))

private theorem tilt_bound (hh : 0 ≤ h) (hb : 0 ≤ β) :
    log (cosh h + β*sinh h) ≤ h + β := by
  rw [← Real.log_exp (h+β)]
  apply Real.log_le_log (zero_lt_one.trans_le (tilt_pos hh hb))
  rw [Real.exp_add]
  have hs := root_pos hh
  have hc := cosh_pos h
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp β) (exp_pos h).le)
  rw [← Real.cosh_add_sinh]
  linarith only [hs,mul_nonneg hb hc.le]

/-- The sign polynomial at tanh h is the numerator divided by cosh(h)^k. -/
theorem tilt_poly (k : ℕ) (h β : ℝ) :
    cosh (k*h) + β*sinh (k*h) = cosh h ^ k * poly k (tanh h) β := by
  have hp : cosh h * (1 + tanh h) = exp h := by
    rw [tanh_eq_sinh_div_cosh, mul_add, mul_one, mul_div_cancel₀ _ (cosh_pos _).ne',
      Real.cosh_add_sinh]
  have hm : cosh h * (1 - tanh h) = exp (-h) := by
    rw [tanh_eq_sinh_div_cosh, mul_sub, mul_one, mul_div_cancel₀ _ (cosh_pos _).ne',
      Real.cosh_sub_sinh]
  have hp' := congrArg (fun z : ℝ => z^k) hp
  have hm' := congrArg (fun z : ℝ => z^k) hm
  simp only [mul_pow, ← Real.exp_natCast_mul, mul_neg] at hp' hm'
  rw [Real.cosh_eq, Real.sinh_eq, ← hp', ← hm', poly, evenP, oddP]
  ring

theorem tilt_energy (hr : 0 < ρ) (hh : 0 ≤ h) (hb : 0 ≤ β)
    (k : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    log (cosh (k*h) + β*z*sinh (k*h)) - k/2*log (1+(1+ρ⁻¹)*sinh h^2) =
      energy ρ z k (tanh h) β := by
  have hx : 0 ≤ tanh h := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (root_pos hh) (cosh_pos _).le
  have hc := cosh_pos h
  rw [tilt_poly, ← PairCount.Original.penalty_tanh hr,
    Real.log_mul (pow_pos hc _).ne' (poly_pos k hx (mul_nonneg hb hz)).ne',
    Real.log_mul (pow_pos hc _).ne' (penalty_pos hr _).ne',
    Real.log_pow, Real.log_pow, energy]
  norm_num
  ring

theorem Law.tilt_summable (H : Law w c a) (hh : 0 ≤ h) (hb : 0 ≤ β) :
    Summable (fun k => w k * log (cosh (k*h) + β*c k*sinh (k*h))) := by
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (H.nonneg k)
    (Real.log_nonneg (tilt_pos (by positivity) (mul_nonneg hb (H.signal k))))) ?_
      ((H.first.mul_right h).add (H.mass.summable.mul_right (β*2)))
  intro k
  rw [mul_assoc (w k), ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (H.nonneg k)
  exact (tilt_bound (by positivity) (mul_nonneg hb (H.signal k))).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (H.bounded k) hb))

theorem Law.energy_hasSum (H : Law w c a) (hρ : 0 < ρ)
    (h₁ : HasSum (fun k => w k * k) D) (hh : 0 ≤ h) (hb : 0 ≤ β) :
    HasSum (fun k => w k * energy ρ (c k) k (tanh h) β)
      (P w c D ρ a h β + a/2*β^2) := by
  unfold P
  rw [sub_add_cancel, div_mul_eq_mul_div, mul_div_assoc D]
  have ht := (H.tilt_summable hh hb).hasSum.sub
    (h₁.mul_right (log (1+(1+ρ⁻¹)*sinh h^2)/2))
  refine ht.congr_fun fun k => ?_
  rw [← tilt_energy hρ hh hb k (H.signal k)]
  ring

/-- The pressure increment at fixed β. The two degree moments and the
mixed first moment are the only quantities left after Jensen's inequality. -/
theorem Law.pressure_increment (H : Law w c a) (hρ : 0 < ρ)
    (h₁ : HasSum (fun k => w k * k) D)
    (h₂ : HasSum (fun k => w k * (k:ℝ)^2) (D*(1+g)))
    (h₃ : HasSum (fun k => w k * k * c k) (D*J))
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : tanh x ≤ tanh y) (hb : 0 ≤ β)
    (ht : 0 ≤ t) (hst : 1 ≤ s*tanh x + t) (hs : 0 ≤ s) :
    P w c D ρ a y β - P w c D ρ a x β ≤
      D * (g-1/ρ) * (u ρ (tanh y)-u ρ (tanh x)) +
      D*J*β*(s*(u ρ (tanh y)-u ρ (tanh x))+t*(tanh y-tanh x)) := by
  let v := u ρ (tanh y)-u ρ (tanh x)
  have h₄ := (h₂.sub (h₁.mul_right (1+1/ρ))).mul_right v
  rw [show D*(1+g) - D*(1+1/ρ) = D*(g-1/ρ) by ring] at h₄
  have h₅ := h₄.add ((h₃.mul_right β).mul_right (s*v + t*(tanh y-tanh x)))
  have h₆ := (H.energy_hasSum hρ h₁ hy hb).sub (H.energy_hasSum hρ h₁ hx hb)
  rw [add_sub_add_right_eq_sub] at h₆
  refine hasSum_le (fun k => ?_) h₆ h₅
  rw [← mul_sub]
  refine (mul_le_mul_of_nonneg_left
    (degree_increment hρ (tanh_nonneg hx) hxy hb ht hst hs k (H.signal k)) (H.nonneg k)).trans_eq ?_
  unfold v
  ring

private theorem tilt_tangent {b z : ℝ} (hh : 0 ≤ h) (hb : 0 ≤ β) (hm : 0 ≤ b)
    (hz : 0 ≤ z) :
    log (cosh h + β*z*sinh h) - log (cosh h + b*z*sinh h) ≤
      z*tanh h / (1 + b*z*tanh h) * (β-b) := by
  have hc := cosh_pos h
  have hp := zero_lt_one.trans_le (tilt_pos hh (mul_nonneg hb hz))
  have hq := zero_lt_one.trans_le (tilt_pos hh (mul_nonneg hm hz))
  refine (log_tangent hp hq).trans_eq ?_
  rw [Real.tanh_eq_sinh_div_cosh, show 1+b*z*(sinh h/cosh h) =
    (cosh h + b*z*sinh h)/cosh h by field_simp]
  field_simp
  ring

theorem Law.quadratic (H : Law w c a) (hh : 0 ≤ h) (hb : 0 ≤ β) {b : ℝ} (hm : 0 ≤ b)
    (hs : HasSum (fun k => w k * (c k * tanh (k*h) / (1 + b * c k * tanh (k*h)))) (a*b)) :
    P w c D ρ a h β ≤ P w c D ρ a h b - a/2 * (β-b)^2 := by
  have hi := (H.tilt_summable hh hb).hasSum.sub (H.tilt_summable hh hm).hasSum
  have hv := hasSum_le (fun k => show
      w k * log (cosh (k*h) + β*c k*sinh (k*h)) - w k * log (cosh (k*h) + b*c k*sinh (k*h)) ≤
      w k * (c k * tanh (k*h) / (1 + b * c k * tanh (k*h))) * (β-b) by
        rw [← mul_sub, mul_assoc (w k)]
        exact mul_le_mul_of_nonneg_left (tilt_tangent (h := (k:ℝ)*h) (by positivity) hb hm (H.signal k)) (H.nonneg k))
    hi (hs.mul_right (β-b))
  unfold P
  linarith only [hv]

end GraphClustering.Pressure.Original
end
