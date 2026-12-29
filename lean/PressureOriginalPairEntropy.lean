module

public import PressureOriginalPairLaw

/-! Relative entropy bounds for the observed four-colour histogram.
At an endpoint its absent product-sign group contributes zero. -/

@[expose] public section
noncomputable section
open Finset Filter Real
open scoped Topology Classical
namespace GraphClustering.PairCount.Original

variable {I : Type} [Fintype I] {l m n : ℕ}
variable {τ σ ρ z δ K ω : ℝ}
variable {a : Color → ℝ}

variable {ω₀ : ℝ}

def loss (K ω₀ ω : ℝ) (l : ℕ) :=
  if |ω| ≤ ω₀ then 4*K^2/(1-ω₀) else 2*K*√l

private theorem entropy_ineq {x y : ℝ} (hx : 0 ≤ x) (hy : x/2 ≤ y) :
    x * (log x - log y) ≤ x-y + (x-y)^2/y := by
  rcases hx.eq_or_lt with h | h
  · subst x
    by_cases h : y = 0
    · simp [h]
    field_simp
    nlinarith
  have hp : 0 < y := by linarith
  rw [← log_div h.ne' hp.ne']
  refine (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos h hp)) hx).trans_eq ?_
  field_simp
  ring

private theorem entropy_linear {x y : ℝ} (hx : 0 ≤ x) (hy : x/2 ≤ y) :
    (x-y)^2/y ≤ |x-y| := by
  have h : |x-y| ≤ y := abs_le.mpr ⟨by linarith,by linarith⟩
  rcases (show 0 ≤ y by linarith).eq_or_lt with h'|h'
  · rw [← h',div_zero]
    exact abs_nonneg _
  rw [div_le_iff₀ h',← sq_abs,sq]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

theorem entropy_bound (hl : 0 < l) (h0 : ω₀ < 1)
    (hh : ∑ i, a i = 1) (ha : ∀ i, 0 ≤ a i) (hb : Balanced a (K/√l)) :
    (l:ℝ) * ∑ i, a i * (log (a i) - log (biased (avg a spin) i)) ≤
      loss K ω₀ (avg a spin) l := by
  let b := biased (avg a spin)
  have he (i : Color) : (l:ℝ) * ((a i-b i)^2/b i) ≤ loss K ω₀ (avg a spin) l / 4 := by
    have hp : 0 < (l:ℝ) := by positivity
    have hd : |a i - b i| ≤ K/√l/2 := diff_bound hh hb i
    unfold loss
    split
    next hw =>
      have hb' : (1-ω₀)/4 ≤ b i := by
        have h := factor_range (sub_pos.mpr h0)
          (show |avg a spin| ≤ 1-(1-ω₀) by linarith) i
        exact div_le_div_of_nonneg_right h.1 (by norm_num)
      have hs := sq_le_sq.mpr (hd.trans (le_abs_self _))
      have hz := div_le_div₀ (sq_nonneg _) hs (by linarith : (0:ℝ) < (1-ω₀)/4) hb'
      refine (mul_le_mul_of_nonneg_left hz hp.le).trans_eq ?_
      rw [div_pow,div_pow,Real.sq_sqrt hp.le]
      field_simp
      ring
    next =>
      have hz := (entropy_linear (ha i) (biased_lower hh ha i)).trans hd
      refine (mul_le_mul_of_nonneg_left hz hp.le).trans_eq ?_
      have hh' : (√l)^2 = l := Real.sq_sqrt hp.le
      field_simp
      nlinarith only [congrArg (fun x => x * K) hh']
  have h (i : Color) : (l:ℝ) * (a i * (log (a i) - log (b i))) ≤
      (l:ℝ)*(a i-b i) + loss K ω₀ (avg a spin) l / 4 := by
    have hs := mul_le_mul_of_nonneg_left (entropy_ineq (ha i) (biased_lower hh ha i))
      (Nat.cast_nonneg l)
    rw [mul_add] at hs
    exact hs.trans (add_le_add le_rfl (he i))
  rw [mul_sum]
  refine (sum_le_sum (s := univ) fun i _ => h i).trans_eq ?_
  rw [sum_add_distrib,← mul_sum,sum_sub_distrib,hh,biased_sum,sum_const,card_univ,
    show Fintype.card Color = 4 by decide,nsmul_eq_mul]
  norm_num
  ring

theorem word_mass_pos {N : State Color} (hl : 0 < l)
    {b : Color → ℝ} (hb : ∀ i, emp l N i / 2 ≤ b i) (i : Color) :
    0 < b i ^ N i := by
  by_cases h : N i = 0
  · simp [h]
  have hp : 0 < emp l N i / 2 := by unfold emp; positivity
  exact pow_pos (hp.trans_le (hb i)) _

theorem word_mass_bound {N : State Color} (hl : 0 < l) (hN : ∑ i, N i = l)
    (h0 : ω₀ < 1) (hb : Balanced (emp l N) (K/√l)) :
    (∏ i, emp l N i ^ N i) ≤ exp (loss K ω₀ (avg (emp l N) spin) l) *
      ∏ i, biased (avg (emp l N) spin) i ^ N i := by
  let b := biased (avg (emp l N) spin)
  have hh := emp_sum hl hN
  have he := entropy_bound hl h0 hh (emp_nonneg l N) hb
  have hp := word_mass_pos (N := N) hl (biased_lower hh (emp_nonneg l N))
  have hq := word_mass_pos (N := N) hl (fun i => half_le_self (emp_nonneg l N i))
  have hu : 0 < ∏ i, b i ^ N i := prod_pos fun i _ => hp i
  apply (log_le_log_iff (emp_mass_pos hl N) (mul_pos (exp_pos _) hu)).mp
  rw [log_mul (exp_pos _).ne' hu.ne', log_exp, log_prod (fun i _ => (hq i).ne'),
    log_prod (fun i _ => (hp i).ne'),← sub_le_iff_le_add,← sum_sub_distrib]
  rw [mul_sum] at he
  refine le_trans (le_of_eq ?_) he
  refine sum_congr rfl fun i _ => ?_
  rw [log_pow,log_pow,← mul_sub,← mul_assoc,show (l:ℝ) * emp l N i = N i by
    rw [emp,mul_div_cancel₀ _ (by positivity)]]

end GraphClustering.PairCount.Original
end
