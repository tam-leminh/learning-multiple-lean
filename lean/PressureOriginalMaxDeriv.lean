module

public import PressureOriginalMaxJensen
public import PressureOriginalMuDeriv

/-! Exact derivative of the maximized pressure and the strict Jensen
comparison from Step 5. Stationarity cancels the derivative of μ. -/

@[expose] public section
noncomputable section
open Finset Filter Real GraphClustering.PairCount
open scoped Topology Classical
namespace GraphClustering.Pressure.Original

variable {w c : ℕ → ℝ} {D ρ a h g J β y x s t : ℝ}

private def tiltSlope (w c : ℕ → ℝ) (a : ℝ) (k : ℕ) (h : ℝ) :=
  w k * (k * G (tanh (k*h)) (mu w c a h*c k)) +
    w k * (c k * tanh (k*h) / (1 + mu w c a h * c k * tanh (k*h))) * muSlope w c a h

private theorem tilt_deriv (H : Law w c a) (k : ℕ) (hh : 0 < h) :
    HasDerivAt (fun z => w k * log (cosh (k*z) + mu w c a z*c k*sinh (k*z)))
      (tiltSlope w c a k h) h := by
  have hi := (hasDerivAt_id' h).const_mul (k:ℝ)
  have hd := ((cosh_deriv (k*h)).comp h hi).add
    (((H.mu_derivAt hh).mul_const (c k)).mul ((sinh_deriv (k*h)).comp h hi))
  have hu := cosh_pos (k*h)
  have hy := H.mu_nonneg hh.le
  have hc := H.signal k
  have hs : 0 ≤ sinh (k*h) := by
    rw [Real.sinh_eq]
    refine div_nonneg (sub_nonneg.mpr (exp_le_exp.mpr ?_)) (by norm_num)
    exact neg_le_self (by positivity)
  have hp : 0 < cosh (k*h) + mu w c a h*c k*sinh (k*h) := by positivity
  refine ((hd.log hp.ne').const_mul (w k)).congr_deriv ?_
  simp only [tiltSlope, G, Pi.add_apply, Pi.mul_apply, Function.comp_apply, Real.tanh_eq_sinh_div_cosh]
  rw [show 1 + sinh (k*h) / cosh (k*h) * (mu w c a h * c k) =
      (cosh (k*h) + mu w c a h*c k*sinh (k*h))/cosh (k*h) by field_simp,
      show 1 + mu w c a h*c k * (sinh (k*h)/cosh (k*h)) =
      (cosh (k*h) + mu w c a h*c k*sinh (k*h))/cosh (k*h) by field_simp]
  field_simp
  ring

theorem derivative_penalty (hρ : 0 < ρ) (D h : ℝ) :
    HasDerivAt (fun z => D/2*log (1 + (1+ρ⁻¹)*sinh z^2))
      (D * G (tanh h) (tanh h/ρ)) h := by
  have hp : 0 < 1 + (1+ρ⁻¹)*sinh h^2 := by positivity
  have hd := (((sinh_deriv h).fun_pow 2).const_mul (1+ρ⁻¹)).const_add 1
  refine ((hd.log hp.ne').const_mul (D/2)).congr_deriv ?_
  simp only [G,Real.tanh_eq_sinh_div_cosh,show 2-1 = (1:ℕ) by decide,pow_one,Nat.cast_ofNat]
  have hc := cosh_pos h
  have he : 1+sinh h/cosh h*(sinh h/cosh h/ρ) =
      (1 + (1+ρ⁻¹)*sinh h^2)/cosh h^2 := by
    field_simp
    rw [Real.cosh_sq]
    ring
  rw [he]
  field_simp

private theorem slope_limit (f d : ℕ → ℝ → ℝ) (B : ℕ → ℝ) (hs : Summable B)
    (hf : ∀ x, 0 < x → Summable (fun k => f k x))
    (hd : ∀ k x, 0 < x → HasDerivAt (f k) (d k x) x)
    (hb : ∀ k x, 0 < x → ‖d k x‖ ≤ B k) (hh : 0 < h) :
    HasDerivAt (fun x => ∑' k, f k x) (∑' k, d k h) h := by
  have hm := Ioi_mem_nhds hh
  have hc (k : ℕ) : ContinuousOn (dslope (f k) h) (Set.Ioi 0) :=
    (continuousOn_dslope hm).mpr ⟨fun x hx =>
      (hd k x hx).continuousAt.continuousWithinAt,(hd k h hh).differentiableAt⟩
  have he (k : ℕ) (x y : ℝ) (hx : 0 < x) (hxy : x < y) :
      ‖(f k y - f k x) / (y-x)‖ ≤ B k := by
    obtain ⟨z,hz,hz'⟩ := exists_hasDerivAt_eq_slope (f k) (d k) hxy
      (fun u hu => (hd k u (hx.trans_le hu.1)).continuousAt.continuousWithinAt)
      (fun u hu => hd k u (hx.trans hu.1))
    rw [← hz']
    exact hb k z (hx.trans hz.1)
  have hu (k : ℕ) (x : ℝ) (hx : x ∈ Set.Ioi 0) :
      ‖dslope (f k) h x‖ ≤ B k := by
    rcases lt_trichotomy h x with h₁ | h₁ | h₁
    · rw [dslope_of_ne _ h₁.ne',slope_def_field]
      exact he k h x hh h₁
    · rw [← h₁,dslope_same,(hd k h hh).deriv]
      exact hb k h hh
    · rw [dslope_of_ne _ h₁.ne,slope_def_field,← neg_sub (f k h),← neg_sub h,neg_div_neg_eq]
      exact he k x h hx h₁
  have ht := (continuousOn_tsum hc hs hu).continuousAt hm
  have hl : Tendsto (fun x => ∑' k, dslope (f k) h x) (𝓝[≠] h) (𝓝 (∑' k, d k h)) := by
    have heq : (∑' k, dslope (f k) h h) = ∑' k, d k h := by
      exact tsum_congr fun k => (dslope_same _ _).trans (hd k h hh).deriv
    rw [← heq]
    exact ht.tendsto.mono_left nhdsWithin_le_nhds
  refine hasDerivAt_iff_tendsto_slope.mpr (hl.congr' ?_)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hm] with x hx hp
  simp only [dslope_of_ne _ (show x ≠ h from hx), slope_def_field, tsum_div_const,
    (hf x hp).tsum_sub (hf h hh)]

private theorem tilt_bound (H : Law w c a) (hD : HasSum (fun k => w k*k) D)
    (k : ℕ) (hh : 0 < h) :
    ‖tiltSlope w c a k h‖ ≤ w k*k*(1+2/a*2) + w k*(2*(D*2/a)) := by
  have hm := H.mu_nonneg hh.le
  have hw := H.nonneg k
  have hz := H.signal k
  have ht := tanh_nonneg (show 0 ≤ (k:ℝ)*h by positivity)
  have hq := G_bound ht (mul_nonneg hm hz)
  have hμ := (H.muSlope_pos hh.le).le
  have hu : muSlope w c a h ≤ (D*2/a) := by
    rw [← rate_diag,← hD.tsum_eq]
    exact H.rate_le hh.le hh.le
  have h₁ : G (tanh (k*h)) (mu w c a h*c k) ≤ 1+2/a*2 := by
    refine hq.2.trans (add_le_add (Real.tanh_lt_one _).le ?_)
    exact mul_le_mul (H.mu_le hh.le) (H.bounded k) hz (hm.trans (H.mu_le hh.le))
  have h₂ : c k * tanh (k*h) / (1+mu w c a h * c k * tanh (k*h)) ≤ 2 :=
    (div_le_self (by positivity) (le_add_of_nonneg_right (by positivity))).trans (H.response_le k h)
  unfold tiltSlope
  rw [Real.norm_eq_abs,abs_of_nonneg (by have := hq.1; positivity)]
  refine add_le_add ?_ ?_
  · rw [mul_assoc (w k)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg k)) hw
  · rw [mul_assoc (w k)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul h₂ hu hμ (by norm_num)) hw

/-- Termwise differentiation under the degree expectation. -/
theorem Law.deriv_tilt (H : Law w c a) (hD : HasSum (fun k => w k*k) D) (hh : 0 < h) :
    HasDerivAt (fun z => ∑' k, w k * log (cosh (k*z) + mu w c a z*c k*sinh (k*z)))
      (meanSlope w c h (mu w c a h) + a * mu w c a h * muSlope w c a h) h := by
  have hm := H.mu_nonneg hh.le
  have hs : HasSum (fun k => tiltSlope w c a k h)
      (meanSlope w c h (mu w c a h) + a * mu w c a h * muSlope w c a h) :=
    (H.G_sum hh.le hm).add ((H.stationary hh.le).mul_right (muSlope w c a h))
  rw [← hs.tsum_eq]
  exact slope_limit (fun k z => w k * log (cosh (k*z) + mu w c a z*c k*sinh (k*z)))
    (tiltSlope w c a) _
    ((H.first.mul_right (1+2/a*2)).add (H.mass.summable.mul_right (2*(D*2/a))))
    (fun _ hz => H.tilt_summable hz.le (H.mu_nonneg hz.le))
    (fun k _ hz => tilt_deriv H k hz) (fun k _ hz => tilt_bound H hD k hz) hh

/-- The envelope derivative. The terms involving μ' cancel by stationarity. -/
theorem Law.max_deriv (H : Law w c a) (A : Moments w c D ρ a g J) (hh : 0 < h) :
    HasDerivAt (fun z => P w c D ρ a z (mu w c a z))
      (meanSlope w c h (mu w c a h) - D*G (tanh h) (tanh h/ρ)) h := by
  have hd := (H.deriv_tilt A.first hh).sub (derivative_penalty A.rho D h)
  refine (hd.sub (((H.mu_derivAt hh).fun_pow 2).const_mul (a/2))).congr_deriv ?_
  norm_num
  ring

theorem Law.max_deriv_jensen (H : Law w c a) (A : Moments w c D ρ a g J) (hh : 0 < h) :
    deriv (fun z => P w c D ρ a z (mu w c a z)) h / D ≤
      G (tanh h) (g*tanh h + J*mu w c a h) - G (tanh h) (tanh h/ρ) ∧
    G (tanh h) (g*tanh h + J*mu w c a h) - G (tanh h) (tanh h/ρ) < 0 := by
  refine ⟨?_,sub_neg.mpr (H.G_decrease A hh)⟩
  rw [(H.max_deriv A hh).deriv,div_le_iff₀ A.mean_pos]
  linarith only [H.G_jensen A hh.le (H.mu_nonneg hh.le)]

private theorem argument_one (H : Law w c a) (k : ℕ) (hh : 0 ≤ h) :
    1 ≤ cosh (k*h) + mu w c a h*c k*sinh (k*h) := by
  have hk : 0 ≤ (k:ℝ)*h := by positivity
  have hs : 0 ≤ sinh (k*h) := by
    rw [Real.sinh_eq]
    exact div_nonneg (sub_nonneg.mpr (exp_le_exp.mpr (neg_le_self hk))) (by norm_num)
  have hc : 1 ≤ cosh (k*h) := by
    nlinarith [Real.cosh_pos (k*h),Real.cosh_sq (k*h),sq_nonneg (sinh (k*h))]
  exact hc.trans (le_add_of_nonneg_right (mul_nonneg
    (mul_nonneg (H.mu_nonneg hh) (H.signal k)) hs))

private theorem tilt_continuous (H : Law w c a) (hx : 0 ≤ x) :
    ContinuousOn (fun z => ∑' k, w k * log (cosh (k*z) + mu w c a z*c k*sinh (k*z)))
      (Set.Icc 0 x) := by
  have ha := H.coeff
  refine continuousOn_tsum (f := fun k z => w k * log (cosh (k*z) + mu w c a z*c k*sinh (k*z)))
    (fun k => ?_) (H.tilt_summable hx (show 0 ≤ 2/a by positivity)) ?_
  · have hm : ContinuousOn (mu w c a) (Set.Icc 0 x) := H.mu_continuous.mono fun _ h => h.1
    refine continuousOn_const.mul (ContinuousOn.log ?_
      (fun _ h => (zero_lt_one.trans_le (argument_one H k h.1)).ne'))
    exact (Real.continuous_cosh.comp (continuous_const.mul continuous_id)).continuousOn.add
      ((hm.mul continuousOn_const).mul
        (Real.continuous_sinh.comp (continuous_const.mul continuous_id)).continuousOn)
  intro k z hz
  have hp := argument_one H k hz.1
  have ht : 0 ≤ (k:ℝ)*z := mul_nonneg (Nat.cast_nonneg _) hz.1
  have hv := mul_le_mul_of_nonneg_left hz.2 (Nat.cast_nonneg k : (0:ℝ) ≤ k)
  have hc : cosh (k*z) ≤ cosh (k*x) := by
    nlinarith [cosh_sq_le ht hv,Real.cosh_pos (k*z),Real.cosh_pos (k*x)]
  have hs : 0 ≤ sinh (k*z) := by
    rw [Real.sinh_eq]
    exact div_nonneg (sub_nonneg.mpr (exp_le_exp.mpr (neg_le_self ht))) (by norm_num)
  have hs' : sinh (k*z) ≤ sinh (k*x) := by
    rw [Real.sinh_eq,Real.sinh_eq]
    exact div_le_div_of_nonneg_right (sub_le_sub (exp_le_exp.mpr hv)
      (exp_le_exp.mpr (neg_le_neg hv))) (by norm_num)
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (H.nonneg k) (Real.log_nonneg hp))]
  refine mul_le_mul_of_nonneg_left (Real.log_le_log (zero_lt_one.trans_le hp)
    (add_le_add hc ?_)) (H.nonneg k)
  exact mul_le_mul (mul_le_mul_of_nonneg_right (H.mu_le hz.1) (H.signal k)) hs' hs
    (mul_nonneg (by positivity) (H.signal k))

theorem Law.max_continuous (H : Law w c a) (D : ℝ) (hρ : 0 < ρ) (hx : 0 ≤ x) :
    ContinuousOn (fun z => P w c D ρ a z (mu w c a z)) (Set.Icc 0 x) := by
  have hm : ContinuousOn (mu w c a) (Set.Icc 0 x) := H.mu_continuous.mono fun _ h => h.1
  have hc : ContinuousOn (fun z : ℝ => 1 + (1+ρ⁻¹)*sinh z^2) (Set.Icc 0 x) := by fun_prop
  exact ((tilt_continuous H hx).sub (continuousOn_const.mul (hc.log (fun _ _ => by
    exact ne_of_gt (by positivity))))).sub (continuousOn_const.mul (hm.pow 2))

theorem Law.max_decrease_jensen (H : Law w c a) (A : Moments w c D ρ a g J) :
    StrictAntiOn (fun z => P w c D ρ a z (mu w c a z)) (Set.Ici 0) := by
  intro x hx y hy hxy
  have he := strictAntiOn_of_deriv_neg (convex_Icc 0 y) (H.max_continuous D A.rho hy)
  refine he ?_ (Set.mem_Icc.mpr ⟨hx,hxy.le⟩) (Set.right_mem_Icc.mpr hy) hxy
  intro z hz
  rw [interior_Icc] at hz
  obtain ⟨hu,hv⟩ := H.max_deriv_jensen A hz.1
  simpa only [zero_mul] using (div_lt_iff₀ A.mean_pos).mp (hu.trans_lt hv)

theorem Law.max_square_jensen (H : Law w c a) (A : Moments w c D ρ a g J)
    (hh : 0 ≤ h) (hb : 0 ≤ β) :
    P w c D ρ a h β ≤ -(a/2)*(β-mu w c a h)^2 := by
  have hi := (H.max_decrease_jensen A).antitoneOn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hh) hh
  rw [H.max_zero D ρ] at hi
  linarith only [hi,H.maximizer D ρ hh hb]

end GraphClustering.Pressure.Original
end
