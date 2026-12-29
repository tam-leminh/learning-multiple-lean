module

public import LikelihoodSignal

/-! Combining the local and far-center exponents with the angular density. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Filter Real GraphClustering.LocalLaw GraphClustering.Reference GraphClustering.Probe
open GraphClustering.Angular
open scoped Topology
namespace GraphClustering.Likelihood.Original

variable {n p ℓ : ℕ} {δ T W H b y r C q : ℝ} {P Q : Population ℓ}

/-- At central fields the complete quartic loss remains. -/
theorem decay_near (P Q : Population ℓ) (n p : ℕ) (y : ℝ)
    (hC : 3*(b*H)+8*W ≤ C) (hq : q ≤ δ/4) :
    decay p y + (level P/2 - δ/4 * gap P Q ^ 2 + (3*(b*H)+8*W)/√n)*y^2 ≤
      3 + Angular.exponent (level P) (gap P Q) C q n p y := by
  have hc := div_le_div_of_nonneg_right hC (sqrt_nonneg (n:ℝ))
  have hs := mul_le_mul_of_nonneg_right hq (sq_nonneg (gap P Q))
  rw [decay,Angular.exponent]
  linarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg y),
    mul_le_mul_of_nonneg_right hs (sq_nonneg y)]

/-- Half of the quartic loss pays for the distant fields. The angular
density retains the other half. -/
theorem decay_far (Q : Population ℓ) (hδ : 0 < δ) (hb : 1 ≤ b) (hr : 0 < r)
    (s : Side n p b) (hl : level P ≤ 1+r/(2*b)) (hy : y ∈ band p)
    (he : (3*(b*H)+8*W)/√n ≤ r/(4*b)) (hq : q ≤ r/2) :
    decay p y + (level P/2 - δ/4 * gap P Q ^ 2 + (3*(b*H)+8*W)/√n)*y^2 +
      ((p:ℝ)*(y/√p)^4/8 - r*n) ≤ 3 + (-q*n) := by
  have hb' := zero_lt_one.trans_le hb
  have hp : (0:ℝ) < p := by exact_mod_cast s.hp
  have hquartic : (p:ℝ)*(y/√p)^4/8 = y^4/(8*p) := by
    rw [div_pow,show (√p)^4 = ((√p)^2)^2 by ring,Real.sq_sqrt hp.le]
    field_simp
  have h₁ : level P/2 - δ/4 * gap P Q ^ 2 + (3*(b*H)+8*W)/√n - 1/2 ≤ r/(2*b) := by
    have hr' : r/(2*b) = 2*(r/(4*b)) := by ring
    linarith only [hl,he,hr',mul_nonneg (show 0 ≤ δ/4 by positivity) (sq_nonneg (gap P Q))]
  have h₂ : r/(2*b) * y^2 ≤ r/2 * n := by
    calc
      _ ≤ r/(2*b) * (b*n) := mul_le_mul_of_nonneg_left
        ((sub_pos.mp (inside hy)).le.trans s.reverse) (by positivity)
      _ = _ := by field_simp
  have h₃ := (mul_le_mul_of_nonneg_right h₁ (sq_nonneg y)).trans h₂
  have h₄ : y^4/(8*p) ≤ y^4/(4*p) := by gcongr; norm_num
  rw [decay,hquartic]
  linarith only [h₃,h₄,mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg n)]

/-- Uniform size threshold in the regime λ ≤ 1 + o(1). The level bound
here is quantitative since the population range alone allows λ up to 2. -/
theorem decay_both (hδ : 0 < δ) (hW : 0 ≤ W) (hb : 1 ≤ b) (hH : 0 < H) (hr : 0 < r) :
    ∀ᶠ n : ℕ in atTop, ∀ {ℓ p : ℕ} {T C q y : ℝ} {P Q : Population ℓ},
      Side n p b → Partners P Q δ T → level P ≤ 1+r/(2*b) → y ∈ band p →
      3*(b*H)+8*W ≤ C → q ≤ δ/4 → q ≤ r/2 →
      decay p y + (level P/2 - δ/4 * gap P Q ^ 2 + (3*(b*H)+8*W)/√n)*y^2 ≤
        3 + Angular.exponent (level P) (gap P Q) C q n p y ∧
      decay p y + (level P/2 - δ/4 * gap P Q ^ 2 + (3*(b*H)+8*W)/√n)*y^2 +
        ((p:ℝ)*(y/√p)^4/8 - r*n) ≤ 3 + (-q*n) := by
  have hb' := zero_lt_one.trans_le hb
  let a := (3*(b*H)+8*W)/(r/(4*b))
  have ha : 0 < a := by unfold a; positivity
  filter_upwards [(Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop a)] with n hn
  intro ℓ p T C q y P Q s _ hl hy hC hq hq'
  refine ⟨decay_near P Q n p y hC hq,decay_far Q hδ hb hr s hl hy ?_ hq'⟩
  change a ≤ √n at hn
  rw [div_le_iff₀ (ha.trans_le hn),mul_comm (r/(4*b))]
  exact (div_le_iff₀ (by positivity : 0 < r/(4*b))).mp hn

end GraphClustering.Likelihood.Original
end
