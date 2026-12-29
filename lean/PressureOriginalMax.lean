module

public import PressureOriginalMaxBase
public import PressureOriginalMu

/-! Decrease of the maximized pressure. Subdivision in tanh h controls
the maximum without differentiating an infinite series of logarithms. -/

@[expose] public section
noncomputable section
open Finset Filter Real GraphClustering.PairCount
open scoped Topology Classical
namespace GraphClustering.Pressure.Original

variable {w c : ℕ → ℝ} {D ρ a h g J β y x s t : ℝ}

private theorem invert (hx : 0 ≤ x) (hx' : x < 1) :
    0 ≤ artanh x ∧ tanh (artanh x) = x := by
  have hh := Real.artanh_le_artanh (by norm_num : (-1:ℝ) < 0) hx' hx
  refine ⟨by simpa using hh, Real.tanh_artanh ?_⟩
  exact ⟨by linarith,hx'⟩

private theorem quadratic_anti {f : ℝ → ℝ} {K : ℝ}
    (hf : ∀ x y, 0 ≤ x → x < y → y < 1 → f y - f x ≤ K * (y-x)^2)
    (hx : 0 ≤ x) (hxy : x < y) (hy : y < 1) : f y ≤ f x := by
  have hi (n : ℕ) : ∀ a b : ℝ, 0 ≤ a → a < b → b < 1 →
      f b - f a ≤ (1/2:ℝ)^n * K * (b-a)^2 := by
    induction n with
    | zero => simpa only [pow_zero,one_mul] using hf
    | succ n ih =>
      intro a b ha hab hb
      have hz : a < (a+b)/2 := by linarith only [hab]
      have hz' : (a+b)/2 < b := by linarith only [hab]
      have hh := add_le_add (ih a _ ha hz (hz'.trans hb)) (ih _ b (ha.trans hz.le) hz' hb)
      rw [pow_succ]
      linarith only [hh]
  have ht := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_const K).mul_const ((y-x)^2)
  rw [zero_mul,zero_mul] at ht
  exact sub_nonpos.mp (ge_of_tendsto ht (Eventually.of_forall fun n => hi n x y hx hxy hy))

/-- The moments from size biasing and the exact coefficient of β². -/
structure Moments (w c : ℕ → ℝ) (D ρ a g J : ℝ) : Prop where
  rho : 0 < ρ
  mean_pos : 0 < D
  mixed : 0 < J
  first : HasSum (fun k => w k * k) D
  second : HasSum (fun k => w k * (k:ℝ)^2) (D*(1+g))
  endpoint : HasSum (fun k => w k * k * c k) (D*J)
  subcritical : g*ρ < 1
  coefficient : a = D*ρ*J^2/(1-g*ρ)

theorem Moments.positive (A : Moments w c D ρ a g J) : 0 < D * (1/ρ-g) :=
  mul_pos A.mean_pos (sub_pos.mpr ((lt_div_iff₀ A.rho).mpr A.subcritical))

theorem Moments.stationary_bound (A : Moments w c D ρ a g J)
    (H : Law w c a) (hh : 0 < h) : D*J*mu w c a h < D*(1/ρ-g)*tanh h := by
  have hb := H.strict_scaled hh A.rho A.subcritical A.mean_pos A.mixed A.endpoint A.coefficient
  have he : (1-g*ρ)*tanh h/ρ = (1/ρ-g)*tanh h := by
    have := A.rho
    field_simp
  rw [he] at hb
  simpa only [mul_assoc] using mul_lt_mul_of_pos_left hb A.mean_pos

theorem Law.maximizer (H : Law w c a) (D ρ : ℝ) (hh : 0 ≤ h) (hb : 0 ≤ β) :
    P w c D ρ a h β ≤ P w c D ρ a h (mu w c a h) - a/2 * (β-mu w c a h)^2 :=
  H.quadratic hh hb (H.mu_nonneg hh) (H.stationary hh)

theorem Law.maximizer_unique (H : Law w c a) (D ρ : ℝ) (hh : 0 ≤ h) (hb : 0 ≤ β) :
    P w c D ρ a h (mu w c a h) ≤ P w c D ρ a h β ↔ β = mu w c a h := by
  refine ⟨fun he => ?_, fun he => by rw [he]⟩
  by_contra hne
  have ht := mul_pos (half_pos H.coeff) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
  linarith only [he,ht,H.maximizer D ρ hh hb]

private def value (w c : ℕ → ℝ) (D ρ a x : ℝ) :=
  P w c D ρ a (artanh x) (mu w c a (artanh x))

private theorem value_increment (A : Moments w c D ρ a g J) (H : Law w c a)
    (hx : 0 ≤ x) (hxy : x < y) (hy : y < 1)
    (ht : 0 ≤ t) (hst : 1 ≤ s*x + t) (hs : 0 ≤ s) :
    value w c D ρ a y - value w c D ρ a x ≤
      (D*J*mu w c a (artanh y)*s - D*(1/ρ-g)) * (u ρ y-u ρ x) +
      D*J*mu w c a (artanh y)*t*(y-x) := by
  obtain ⟨hx₀,hx₁⟩ := invert hx (hxy.trans hy)
  obtain ⟨hy₀,hy₁⟩ := invert (hx.trans hxy.le) hy
  have hm := H.mu_nonneg hy₀
  have he := H.pressure_increment A.rho A.first A.second A.endpoint hx₀ hy₀
    (by rw [hx₁,hy₁]; exact hxy.le) hm ht (by rwa [hx₁]) hs
  rw [hx₁,hy₁] at he
  have hu := (H.maximizer D ρ hx₀ hm).trans (sub_le_self _
    (mul_nonneg (half_pos H.coeff).le (sq_nonneg _)))
  unfold value
  linarith only [he,hu]

private theorem value_stationary (A : Moments w c D ρ a g J) (H : Law w c a)
    (hy : 0 < y) (hy' : y < 1) :
    D*J*mu w c a (artanh y) < D*(1/ρ-g)*y := by
  obtain ⟨hy₀,hy₁⟩ := invert hy.le hy'
  have hp : 0 < artanh y := by
    refine hy₀.lt_of_ne fun he => ?_
    rw [← he, tanh_zero] at hy₁
    exact hy.ne hy₁
  simpa only [hy₁] using A.stationary_bound H hp

private theorem value_anti (A : Moments w c D ρ a g J) (H : Law w c a)
    (hx : 0 ≤ x) (hxy : x < y) (hy : y < 1) :
    value w c D ρ a y ≤ value w c D ρ a x := by
  refine quadratic_anti (K := D*(1/ρ-g)) ?_ hx hxy hy
  intro u₁ u₂ h₁ h₁₂ h₂
  have hp := h₁.trans_lt h₁₂
  have hd := sub_pos.mpr h₁₂
  have ht := value_increment (s := 1/u₂) (t := (u₂-u₁)/u₂) A H h₁ h₁₂ h₂
    (by positivity) (by field_simp; linarith) (by positivity)
  have hh := (div_lt_iff₀ hp).mpr (value_stationary A H hp h₂)
  rw [← mul_one_div] at hh
  have hm := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hh.le)
    (sub_nonneg.mpr (u_lt A.rho h₁ h₁₂).le)
  have hl := mul_le_mul_of_nonneg_right hh.le (sq_nonneg (u₂-u₁))
  refine ht.trans ?_
  rw [show (u₂-u₁)/u₂ = 1/u₂*(u₂-u₁) by ring]
  linarith only [hm,hl]

private theorem value_strict (A : Moments w c D ρ a g J) (H : Law w c a)
    (hx : 0 ≤ x) (hxy : x < y) (hy : y < 1) :
    value w c D ρ a y < value w c D ρ a x := by
  have hp := A.positive
  have hs := (div_lt_iff₀' hp).mpr (value_stationary A H (hx.trans_lt hxy) hy)
  obtain ⟨z,hz,hz'⟩ := exists_between (max_lt hxy hs)
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hz
  have h₃ := hx.trans_lt h₁
  have ht := value_increment (s := 1/z) (t := 0) A H h₃.le hz' hy
    le_rfl (by rw [add_zero,one_div,inv_mul_cancel₀ h₃.ne']) (by positivity)
  have hh := (div_lt_iff₀ h₃).mpr ((div_lt_iff₀' hp).mp h₂)
  rw [← mul_one_div] at hh
  rw [mul_zero,zero_mul,add_zero] at ht
  exact (sub_neg.mp (ht.trans_lt (mul_neg_of_neg_of_pos (sub_neg.mpr hh)
    (sub_pos.mpr (u_lt A.rho h₃.le hz'))))).trans_le (value_anti A H hx h₁ (hz'.trans hy))

/-- Strict decrease of the maximized pressure, including the left endpoint. -/
theorem Law.max_decrease (H : Law w c a) (A : Moments w c D ρ a g J) :
    StrictAntiOn (fun h => P w c D ρ a h (mu w c a h)) (Set.Ici 0) := by
  intro x hx y _ hxy
  have ht : tanh x < tanh y := by
    by_contra! he
    have hi := Real.artanh_le_artanh (Real.neg_one_lt_tanh _) (Real.tanh_lt_one _) he
    rw [Real.artanh_tanh,Real.artanh_tanh] at hi
    exact hxy.not_ge hi
  simpa only [value,Real.artanh_tanh] using
    value_strict A H (tanh_nonneg hx) ht (Real.tanh_lt_one _)

theorem Law.max_zero (H : Law w c a) (D ρ : ℝ) :
    P w c D ρ a 0 (mu w c a 0) = 0 := by
  simp [P,H.mu_zero]

/-- The sharp negative square in Step 5 uses the actual stationary point. -/
theorem Law.max_square (H : Law w c a) (hρ : 0 < ρ) (hD : 0 < D) (hJ : 0 < J)
    (h₁ : HasSum (fun k => w k * k) D)
    (h₂ : HasSum (fun k => w k * (k:ℝ)^2) (D*(1+g)))
    (h₃ : HasSum (fun k => w k * k * c k) (D*J))
    (hg : g*ρ < 1) (ha : a = D*ρ*J^2/(1-g*ρ)) (hh : 0 ≤ h) (hb : 0 ≤ β) :
    P w c D ρ a h β ≤ -(a/2)*(β-mu w c a h)^2 := by
  have A : Moments w c D ρ a g J := ⟨hρ,hD,hJ,h₁,h₂,h₃,hg,ha⟩
  have hi := (H.max_decrease A).antitoneOn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hh) hh
  rw [H.max_zero D ρ] at hi
  linarith only [hi, H.maximizer D ρ hh hb]

end GraphClustering.Pressure.Original
end
