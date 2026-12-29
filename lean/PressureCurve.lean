module

public import PressureDeriv

/-! A quadratic upper bound centred on a straight line. -/

@[expose] public section
noncomputable section
open Finset Filter Real GraphClustering.PairCount
open scoped Topology Classical
namespace GraphClustering.Pressure

variable {k : ℕ} {x y ρ b c A : ℝ}
variable {f : ℝ → ℝ} {d : ℝ}


def upper (ρ c A : ℝ) (k : ℕ) (x b : ℝ) :=
  k*((k:ℝ)-1-1/ρ+c*A)*u ρ x + k*c * (b^2/(2*A) - (b-A*x)^2/(8*A))

theorem deriv_upper (k : ℕ) (hr : 0 < ρ) (c A : ℝ) (hf : HasDerivAt f d x) :
    HasDerivAt (fun t => upper ρ c A (k+1) t (f t))
      (((k:ℝ)+1)*(k-1/ρ+c*A)*x/(penalty ρ x)^2 +
        ((k:ℝ)+1)*c*(f x*d/A - (f x-A*x)*(d-A)/(4*A))) x := by
  have h₁ := (deriv_u hr x).const_mul (↑(k+1:ℕ)*((↑(k+1:ℕ):ℝ)-1-1/ρ+c*A))
  have h₂ := ((hf.fun_pow 2).div_const (2*A)).sub
    (((hf.sub ((hasDerivAt_id' x).const_mul A)).fun_pow 2).div_const (8*A))
  refine (h₁.add (h₂.const_mul (↑(k+1:ℕ)*c))).congr_deriv ?_
  simp only [Pi.sub_apply,Nat.cast_add,Nat.cast_one]
  simp only [show 2 - 1 = (1:ℕ) by decide, pow_one, Nat.cast_ofNat]
  rw [div_mul_eq_div_div, div_mul_eq_div_div, div_mul_eq_div_div]
  ring

theorem compare_curve {F : ℝ → ℝ} (hxy : x ≤ y)
    (h : ∀ t ∈ Set.Icc x y, ∃ r, HasDerivAt F r t ∧ 0 ≤ r) :
    F x ≤ F y := by
  have hd : ∀ t ∈ Set.Icc x y, DifferentiableAt ℝ F t := by
    intro t ht
    obtain ⟨_,hr,_⟩ := h t ht
    exact hr.differentiableAt
  have hc : ContinuousOn F (Set.Icc x y) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  refine monotoneOn_of_deriv_nonneg (convex_Icc x y) hc (fun t ht =>
    (hd t (interior_subset ht)).differentiableWithinAt) ?_ (Set.left_mem_Icc.mpr hxy)
    (Set.right_mem_Icc.mpr hxy) hxy
  intro t ht
  obtain ⟨_,hr,hr'⟩ := h t (interior_subset ht)
  rwa [hr.deriv]

theorem line_bound (k : ℕ) (hr : 0 < ρ) (hc : 0 ≤ c) (hA : 0 < A) (hx : 0 ≤ x) :
    energy ρ c (k+1) x (A*x) ≤ upper ρ c A (k+1) x (A*x) := by
  let F := fun t => upper ρ c A (k+1) t (A*t) - energy ρ c (k+1) t (A*t)
  have h₀ : F 0 = 0 := by
    norm_num [F,upper,energy,u,penalty,poly,evenP,oddP]
  rw [← sub_nonneg]
  change 0 ≤ F x
  rw [← h₀]
  apply compare_curve hx
  intro t ht
  have hf : HasDerivAt (fun z => A*z) A t := by simpa using (hasDerivAt_id' t).const_mul A
  obtain ⟨r,hd,he⟩ := energy_slope k hr ht.1 hc (mul_nonneg hA.le ht.1) hf hA.le
  refine ⟨_,(deriv_upper k hr c A hf).sub hd,sub_nonneg.mpr (he.trans_eq ?_)⟩
  rw [sub_self,zero_mul,zero_div,sub_zero,mul_div_cancel_right₀ _ hA.ne']
  ring

theorem tail_slope (hr : 0 < ρ) (hr' : ρ ≤ 1) (hx : 0 ≤ x) (hx' : x ≤ ρ)
    (h : b ≤ A*x) : (b-A*x)/(penalty ρ x)^2 ≤ (b-A*x)/4 := by
  obtain ⟨h₁,h₂⟩ := penalty_range hr hr' (by rwa [abs_of_nonneg hx] : |x| ≤ ρ)
  have hp := penalty_pos hr x
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  exact mul_le_mul_of_nonpos_left (by nlinarith) (sub_nonpos.mpr h)

theorem below_line (k : ℕ) (hr : 0 < ρ) (hr' : ρ ≤ 1) (hc : 0 ≤ c) (hA : 0 < A)
    (hx' : x ≤ ρ) (hb : 0 ≤ b) (h : b ≤ A*x) :
    energy ρ c (k+1) x b ≤ upper ρ c A (k+1) x b := by
  let F := fun t => upper ρ c A (k+1) t b - energy ρ c (k+1) t b
  have hb' : 0 ≤ b/A := by positivity
  have h₀ : 0 ≤ F (b/A) := by
    have h₁ := line_bound k hr hc hA hb'
    rw [mul_div_cancel₀ _ hA.ne'] at h₁
    exact sub_nonneg.mpr h₁
  refine sub_nonneg.mp (h₀.trans (compare_curve (y := x) ((div_le_iff₀' hA).mpr h) ?_))
  intro t ht
  have h₁ := hb'.trans ht.1
  have hf := hasDerivAt_const t b
  obtain ⟨r,hd,he⟩ := energy_slope k hr h₁ hc hb hf le_rfl
  have hu := tail_slope hr hr' h₁ (ht.2.trans hx') ((div_le_iff₀' hA).mp ht.1)
  refine ⟨_,(deriv_upper k hr c A hf).sub hd,sub_nonneg.mpr (he.trans ?_)⟩
  have hs : b*0/A - (b-A*t)*(0-A)/(4*A) = (b-A*t)/4 := by field_simp; ring
  rw [hs]
  refine le_trans (le_of_eq ?_) (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ ((k:ℝ)+1)*c)))
  ring

theorem above_line (k : ℕ) (hr : 0 < ρ) (hc : 0 ≤ c) (hA : 0 < A)
    (hx : 0 ≤ x) (h : A*x ≤ b) :
    energy ρ c (k+1) x b ≤ upper ρ c A (k+1) x b := by
  have hb := (mul_nonneg hA.le hx).trans h
  have h₀ := line_bound k hr hc hA hx
  have hp := poly_pos (k+1) hx (mul_nonneg (mul_nonneg hA.le hx) hc)
  have hu := log_tangent (poly_pos (k+1) hx (mul_nonneg hb hc)) hp
  have he : energy ρ c (k+1) x b - energy ρ c (k+1) x (A*x) ≤
      (b-A*x)*c*((↑(k+1:ℕ):ℝ)*x) := by
    unfold energy
    rw [sub_sub_sub_cancel_right]
    refine hu.trans ((div_le_iff₀ hp).mpr ?_)
    have hm := mul_le_mul_of_nonneg_left (odd_bound (k+1) hx (mul_nonneg (mul_nonneg hA.le hx) hc))
      (mul_nonneg (sub_nonneg.mpr h) hc)
    unfold poly at *
    linarith only [hm]
  have hd : (b-A*x)*c*((↑(k+1:ℕ):ℝ)*x) ≤
      upper ρ c A (k+1) x b - upper ρ c A (k+1) x (A*x) := by
    unfold upper
    field_simp
    linarith only [mul_nonneg (mul_nonneg hc hr.le) (sq_nonneg (b-A*x))]
  linarith only [h₀,he,hd]

theorem pressure_degree (k : ℕ) (hr : 0 < ρ) (hr' : ρ ≤ 1) (hc : 0 ≤ c)
    (hA : 0 < A) (hx : 0 ≤ x) (hx' : x ≤ ρ) (hb : 0 ≤ b) :
    energy ρ c k x b ≤ upper ρ c A k x b := by
  cases k with
  | zero => norm_num [energy,poly,evenP,oddP,upper]
  | succ k =>
    rcases le_total b (A*x) with h | h
    · exact below_line k hr hr' hc hA hx' hb h
    · exact above_line k hr hc hA hx h

end GraphClustering.Pressure
end
