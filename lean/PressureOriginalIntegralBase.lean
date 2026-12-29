module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! Gaussian integration for the monotone field coordinate in Lemma 25, Step 6. -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Real
open scoped ENNReal Topology Classical
namespace GraphClustering.Pressure.Original

variable {μ : ℝ → ℝ} {γ R d : ℝ} {n : ℕ}



/-- Choose the closest field point by clipping the target to the range of μ.
The inverse slope controls deviations from that point, including at both ends. -/
theorem field_center (hR : 0 ≤ R) (hμ : ContinuousOn μ (Set.Icc 0 R))
    (hs : ∀ ⦃x y : ℝ⦄, 0 ≤ x → x ≤ y → y ≤ R → d * (y - x) ≤ μ y - μ x) (b : ℝ) :
    ∃ t ∈ Set.Icc (0:ℝ) R, ∀ x ∈ Set.Icc (0:ℝ) R, d * |x - t| ≤ |b - μ x| := by
  rcases le_total b (μ 0) with h | h
  · refine ⟨0, ⟨le_rfl,hR⟩, fun x hx => ?_⟩
    rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]
    exact (hs le_rfl hx.1 hx.2).trans
      ((sub_le_sub_left h _).trans (by rw [abs_sub_comm]; exact le_abs_self _))
  rcases le_total (μ R) b with h' | h'
  · refine ⟨R, ⟨hR,le_rfl⟩, fun x hx => ?_⟩
    rw [abs_sub_comm x,abs_of_nonneg (sub_nonneg.mpr hx.2)]
    exact (hs hx.1 hx.2 le_rfl).trans ((sub_le_sub_right h' _).trans (le_abs_self _))
  obtain ⟨t,ht,rfl⟩ := intermediate_value_Icc hR hμ (show b ∈ Set.Icc _ _ from ⟨h,h'⟩)
  refine ⟨t,ht,fun x hx => ?_⟩
  rcases le_total x t with he | he
  · rw [abs_sub_comm x,abs_of_nonneg (sub_nonneg.mpr he)]
    exact (hs hx.1 he ht.2).trans (le_abs_self _)
  rw [abs_of_nonneg (sub_nonneg.mpr he),abs_sub_comm (μ t)]
  exact (hs ht.1 he hx.2).trans (le_abs_self _)

theorem field_integrable (hμ : ContinuousOn μ (Set.Icc 0 R)) (γ b : ℝ) (n : ℕ) :
    IntegrableOn (fun h : ℝ => exp (-γ*n*(b - μ |h|)^2)) (Set.Icc (-R) R) := by
  have hc : ContinuousOn (fun h : ℝ => μ |h|) (Set.Icc (-R) R) :=
    hμ.comp continuous_abs.continuousOn (fun h hh => ⟨abs_nonneg h,abs_le.mpr hh⟩)
  apply ContinuousOn.integrableOn_Icc
  exact continuous_exp.comp_continuousOn (continuousOn_const.mul ((continuousOn_const.sub hc).pow 2))

theorem field_domination (hd : 0 < d) (hγ : 0 < γ) (n : ℕ) (b t h : ℝ)
    (hgap : d * |(|h| - t)| ≤ |b - μ (|h|)|) :
    exp (-γ*n*(b - μ |h|)^2) ≤
      exp (-(γ * d^2 * n)*(h-t)^2) + exp (-(γ * d^2 * n)*(h+t)^2) := by
  have ha := pow_le_pow_left₀ (mul_nonneg hd.le (abs_nonneg _)) hgap 2
  rw [mul_pow,sq_abs,sq_abs] at ha
  have hb := mul_le_mul_of_nonpos_left ha (show -γ*(n:ℝ) ≤ 0 by
    rw [neg_mul]; exact neg_nonpos.mpr (by positivity))
  apply le_trans (exp_le_exp.mpr hb)
  rcases le_total 0 h with hh | hh
  · rw [abs_of_nonneg hh,show -γ*n*(d^2*(h-t)^2) = -(γ*d^2*n)*(h-t)^2 by ring]
    exact le_add_of_nonneg_right (exp_pos _).le
  rw [abs_of_nonpos hh,show -γ*n*(d^2*(-h-t)^2) = -(γ*d^2*n)*(h+t)^2 by ring]
  exact le_add_of_nonneg_left (exp_pos _).le

theorem field_pair_integral (hd : 0 < d) (hγ : 0 < γ) (hn : 0 < n) (t : ℝ) :
    √n * (∫ h : ℝ, exp (-(γ*d^2*n)*(h-t)^2) + exp (-(γ*d^2*n)*(h+t)^2)) =
      2 * √(π / (γ*d^2)) := by
  have hp : 0 < γ*d^2*(n:ℝ) := by positivity
  have hi := integrable_exp_neg_mul_sq hp
  rw [integral_add (hi.comp_sub_right t) (hi.comp_add_right t),
    integral_sub_right_eq_self (fun x : ℝ => exp (-(γ*d^2*n)*x^2)) t,
    integral_add_right_eq_self (fun x : ℝ => exp (-(γ*d^2*n)*x^2)) t,integral_gaussian,
    ← div_div,Real.sqrt_div' _ (Nat.cast_nonneg n)]
  have hn' : 0 < √(n:ℝ) := by positivity
  field_simp
  ring

/-- The two translations come from the signs of the field. Multiplying by
the mesh prefactor cancels the Gaussian width, uniformly in the target b. -/
theorem field_integral (hR : 0 ≤ R) (hμ : ContinuousOn μ (Set.Icc 0 R))
    (hd : 0 < d)
    (hs : ∀ ⦃x y : ℝ⦄, 0 ≤ x → x ≤ y → y ≤ R → d * (y - x) ≤ μ y - μ x)
    (hγ : 0 < γ) (n : ℕ) (b : ℝ) :
    √n * (∫ h in Set.Icc (-R) R, exp (-γ*n*(b - μ |h|)^2)) ≤
      2 * √(π / (γ*d^2)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Nat.cast_zero,Real.sqrt_zero,zero_mul]
    positivity
  obtain ⟨t,_,hg⟩ := field_center hR hμ hs b
  have hi := integrable_exp_neg_mul_sq (show 0 < γ*d^2*(n:ℝ) by positivity)
  have hi' := (hi.comp_sub_right t).add (hi.comp_add_right t)
  rw [← field_pair_integral hd hγ hn t]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (setIntegral_le_integral
    (s := Set.Icc (-R) R) hi' (Eventually.of_forall (fun _ =>
      add_nonneg (exp_pos _).le (exp_pos _).le)))) (Real.sqrt_nonneg _)
  refine setIntegral_mono_on (field_integrable hμ γ b n) hi'.integrableOn measurableSet_Icc
    (fun h hh => ?_)
  exact field_domination hd hγ n b t h (hg |h| ⟨abs_nonneg h,abs_le.mpr hh⟩)

theorem field_lintegral (hR : 0 ≤ R) (hμ : ContinuousOn μ (Set.Icc 0 R))
    (hd : 0 < d)
    (hs : ∀ ⦃x y : ℝ⦄, 0 ≤ x → x ≤ y → y ≤ R → d * (y - x) ≤ μ y - μ x)
    (hγ : 0 < γ) (n : ℕ) (b : ℝ) :
    ENNReal.ofReal (√n) *
      (∫⁻ h in Set.Icc (-R) R, ENNReal.ofReal (exp (-γ*n*(b - μ |h|)^2))) ≤
      ENNReal.ofReal (2 * √(π / (γ*d^2))) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (field_integrable hμ γ b n)
    (Eventually.of_forall fun _ => (exp_pos _).le),
    ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (field_integral hR hμ hd hs hγ n b)

end GraphClustering.Pressure.Original
end
