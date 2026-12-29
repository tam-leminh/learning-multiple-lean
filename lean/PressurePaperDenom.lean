module

public import PressurePaperDenomBase

/-! The two conditional sign counts have bounded entropy cost at central
overlap, and at most square-root cost uniformly up to either endpoint. -/

@[expose] public section
noncomputable section
open Finset Filter Real
open scoped Topology Classical
namespace GraphClustering.PairCount.Original

variable {I : Type} [Fintype I] {l m n : ℕ} {K ω₀ : ℝ} {N : State Color}

private theorem log_ratio_bound {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x*log (2*x/(x+y)) ≤ x*(2*x/(x+y)-1) := by
  rcases hx.eq_or_lt with h|h
  · simp [← h]
  exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by positivity)) hx

theorem binCost_bounds (a b : ℕ) :
    binCost a b ≤ 4*((a:ℝ)-((a:ℝ)+b)/2)^2/(a+b) ∧
    binCost a b ≤ 2*|(a:ℝ)-((a:ℝ)+b)/2| := by
  have ha := Nat.cast_nonneg (α := ℝ) a
  have hb := Nat.cast_nonneg (α := ℝ) b
  rcases (add_nonneg ha hb).eq_or_lt with h|h
  · have he : (a:ℝ) = 0 := by linarith
    have he' : (b:ℝ) = 0 := by linarith
    simp [binCost,he,he']
  have ht := add_le_add (log_ratio_bound ha hb) (log_ratio_bound hb ha)
  rw [add_comm (b:ℝ)] at ht
  have he : binCost a b ≤ 4*((a:ℝ)-((a:ℝ)+b)/2)^2/(a+b) := by
    refine ht.trans_eq ?_
    field_simp
    ring
  refine ⟨he, he.trans ?_⟩
  rw [div_le_iff₀ h,← sq_abs]
  have hh : 2*|(a:ℝ)-((a:ℝ)+b)/2| ≤ a+b := by
    rw [← abs_of_pos (by norm_num : (0:ℝ)<2),← abs_mul]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  linarith only [mul_le_mul_of_nonneg_left hh
    (abs_nonneg ((a:ℝ)-((a:ℝ)+b)/2))]

theorem spinSize_lower (hl : 0 < l) (hN : ∑ i, N i = l)
    (hw : |avg (emp l N) spin| ≤ ω₀) (s : Bool) :
    (1-ω₀)*l/2 ≤ spinSize N s := by
  have he := spinSize_exact hl hN s
  have ha : |bit s * avg (emp l N) spin| ≤ ω₀ := by rwa [abs_mul,abs_bit,one_mul]
  have ht : 1-ω₀ ≤ 2*(spinSize N s:ℝ)/l := by rw [he]; linarith only [(abs_le.mp ha).1]
  rw [le_div_iff₀ (by positivity)] at ht
  linarith only [ht]

theorem spin_loss (hl : 0 < l) (hN : ∑ i, N i = l)
    (h0 : ω₀ < 1) (hb : Balanced (emp l N) (K/√l)) (s : Bool) :
    binCost (N (true,s)) (N (false,!s)) ≤ loss K ω₀ (avg (emp l N) spin) l / 2 := by
  have hh := spinSize_departure_le hl hb s
  have hu := binCost_bounds (N (true,s)) (N (false,!s))
  rw [← Nat.cast_add] at hu
  change binCost _ _ ≤ 4*((N (true,s):ℝ)-(spinSize N s:ℝ)/2)^2/(spinSize N s) ∧
    binCost _ _ ≤ 2*|(N (true,s):ℝ)-(spinSize N s:ℝ)/2| at hu
  unfold loss
  split
  next hw =>
    have hp : 0 < (1-ω₀)*l/2 := by have := sub_pos.mpr h0; positivity
    have hs := sq_le_sq.mpr (hh.trans (le_abs_self _))
    refine hu.1.trans ((div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hs
      (by norm_num : (0:ℝ) ≤ 4)) hp (spinSize_lower hl hN hw s)).trans_eq ?_)
    rw [div_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg l)]
    have := sub_pos.mpr h0
    field_simp
  next => linarith only [hu.2,hh]

/-- The uniform-color denominator, via its three binomial masses and
their Stirling corrections, including an empty product-sign group. -/
theorem paper_denominator (hl : 0 < l) (hI : Fintype.card I = l) (g : I → Color)
    (h0 : ω₀ < 1) (hb : Balanced (emp l (hist g)) (K/√l)) :
    let ω := avg (emp l (hist g)) spin
    exp (-(l:ℝ)*information ω - loss K ω₀ ω l) / (exp 1 ^ 4 * √l ^ 3) ≤
      atom (biased 0) l (hist g) := by
  intro ω
  have hn := (hist_sum g).trans hI
  have he := mode_lower hl hn
  rw [← binomial_mode hl hn] at he
  have hp : 0 ≤ atom (biased 0) l (hist g) := by
    rw [fair_factorization hn]
    exact (mul_pos (mul_pos (fair_pos _ _) (fair_pos _ _)) (fair_pos _ _)).le
  have h₁ := spin_loss hl hn h0 hb true
  have h₂ := spin_loss hl hn h0 hb false
  simp only [Bool.not_true,Bool.not_false] at h₁ h₂
  rw [show -(l:ℝ)*information ω - loss K ω₀ ω l =
    -(l*information ω + loss K ω₀ ω l) by ring, exp_neg,
    show ∀ t u : ℝ, t⁻¹/u = (1/u)/t by intros; ring, div_le_iff₀ (exp_pos _)]
  refine he.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (add_le_add le_rfl ?_)) hp)
  unfold ω
  linarith only [h₁,h₂]

end GraphClustering.PairCount.Original
end
