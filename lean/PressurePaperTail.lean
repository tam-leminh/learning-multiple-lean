module

public import PressureOriginalPairLaw

/-! The uniform component in a mixture of pair laws. A binomial count
below a quarter of its mean has an exponential bound. Above this threshold
the inverse power is controlled at the full sample size. -/

@[expose] public section
noncomputable section
namespace GraphClustering.PairCount.Paper

open Real Finset

variable {p : ℝ}

def binCost (p : ℝ) : ℝ := (16/p)^2 + (4/p)^3

theorem binCost_pos (hp : 0 < p) : 0 < binCost p := by unfold binCost; positivity

private def binTerm (m : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  (m.choose k:ℝ) * p^k * (1-p)^(m-k)

private theorem binTerm_nonneg (m k : ℕ) (hp : 0 < p) (hp' : p ≤ 1) :
    0 ≤ binTerm m p k := by
  have := sub_nonneg.mpr hp'
  unfold binTerm
  positivity

private theorem bin_mgf (m : ℕ) (p a : ℝ) :
    (∑ k ∈ range (m+1), binTerm m p k * a^k) = (p*a + (1-p))^m := by
  rw [add_pow]
  refine sum_congr rfl fun k _ => ?_
  rw [binTerm, mul_pow]
  ring

private theorem bin_sum (m : ℕ) (p : ℝ) :
    (∑ k ∈ range (m+1), binTerm m p k) = 1 := by
  simpa only [one_pow,mul_one,add_sub_cancel] using bin_mgf m p 1

/-- The lower tail is bounded by the exponential moment at -1. -/
theorem bin_lower_tail (m : ℕ) (hp : 0 < p) (hp' : p ≤ 1) :
    (∑ k ∈ range (m+1), if (k:ℝ) ≤ p*m/4 then
      (m.choose k:ℝ) * p^k * (1-p)^(m-k) else 0) ≤ exp (-(p*m/4)) := by
  have hb : exp (-1) ≤ 1/2 := by
    rw [exp_neg, ← one_div, one_div_le_one_div (exp_pos _) (by norm_num)]
    linarith only [Real.add_one_le_exp 1]
  have hbase : p * exp (-1) + (1-p) ≤ exp (-p/2) := by
    linarith only [mul_le_mul_of_nonneg_left hb hp.le, Real.add_one_le_exp (-p/2)]
  have h₀ := sub_nonneg.mpr hp'
  calc
    _ ≤ (∑ k ∈ range (m+1), binTerm m p k * exp (-1)^k) * exp (p*m/4) := by
      rw [sum_mul]
      refine sum_le_sum fun k _ => ?_
      have hk := binTerm_nonneg m k hp hp'
      rw [mul_assoc (binTerm m p k), ← Real.exp_natCast_mul, ← Real.exp_add]
      split
      · rename_i hl
        exact le_mul_of_one_le_right hk (Real.one_le_exp_iff.mpr (by linarith only [hl]))
      · exact mul_nonneg hk (Real.exp_pos _).le
    _ ≤ exp (-p/2)^m * exp (p*m/4) := by
      rw [bin_mgf]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hbase _)
        (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; ring

/-- An explicit polynomial bound for the exceptional binomial probability,
including m = 0. -/
theorem exp_le_bin (m : ℕ) (hp : 0 < p) (hp' : p ≤ 1) :
    exp (-(p*m/4)) ≤ (16/p)^2 / (√(2*(m:ℝ)+1))^3 := by
  have h₁ : 1 ≤ √(2*(m:ℝ)+1) := by
    simp
  have hm : 2*(m:ℝ)+1 ≤ 16/p * exp (p*m/8) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hp]
    linarith only [hp', Real.add_one_le_exp (p*m/8)]
  rw [exp_neg, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  calc
    _ ≤ (√(2*(m:ℝ)+1))^4 := pow_le_pow_right₀ h₁ (by decide)
    _ = (2*(m:ℝ)+1)^2 := by rw [show 4 = 2*2 by decide, pow_mul, sq_sqrt (by positivity)]
    _ ≤ (16/p * exp (p*m/8))^2 := pow_le_pow_left₀ (by positivity) hm _
    _ = _ := by
      rw [mul_pow, sq (exp _), ← Real.exp_add]
      congr 2
      ring

private theorem large_k (m k : ℕ) (hp : 0 < p) (hp' : p ≤ 1) (hk : p*m/4 < (k:ℝ)) :
    1/(√(2*(k:ℝ)+1))^3 ≤ (4/p)^3 / (√(2*(m:ℝ)+1))^3 := by
  have h₁ : 1 ≤ 4/p := (le_div_iff₀ hp).mpr (by linarith)
  have h₂ : 2*(m:ℝ)+1 ≤ (4/p)*(2*(k:ℝ)+1) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hp]
    linarith only [hp',hk]
  have h₃ : √(2*(m:ℝ)+1) ≤ (4/p)*√(2*(k:ℝ)+1) := by
    rw [Real.sqrt_le_iff, mul_pow, sq_sqrt (by positivity)]
    exact ⟨by positivity, h₂.trans
      (mul_le_mul_of_nonneg_right (le_self_pow₀ h₁ (by decide)) (by positivity))⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) h₃ _

/-- Averaging the inverse cube of the square-root volume over the number
of uniform pairs preserves its order, uniformly in the total count. -/
theorem bin_le (m : ℕ) (hp : 0 < p) (hp' : p ≤ 1) :
    (∑ k ∈ range (m+1), (m.choose k:ℝ) * p^k * (1-p)^(m-k) *
      (1/(√(2*(k:ℝ)+1))^3)) ≤ binCost p / (√(2*(m:ℝ)+1))^3 := by
  let a := (4/p)^3 / (√(2*(m:ℝ)+1))^3
  have ha : 0 ≤ a := by unfold a; positivity
  calc
    _ ≤ (∑ k ∈ range (m+1), if (k:ℝ) ≤ p*m/4 then binTerm m p k else 0) +
        (∑ k ∈ range (m+1), binTerm m p k) * a := by
      rw [sum_mul, ← sum_add_distrib]
      refine sum_le_sum fun k _ => ?_
      have h₀ := binTerm_nonneg m k hp hp'
      split
      · have hu : 1 ≤ √(2*(k:ℝ)+1) := by
          simp
        exact (mul_le_of_le_one_right h₀ ((div_le_one (by positivity)).mpr
          (one_le_pow₀ hu))).trans (le_add_of_nonneg_right (mul_nonneg h₀ ha))
      · rename_i hk
        rw [zero_add]
        exact mul_le_mul_of_nonneg_left (large_k m k hp hp' (lt_of_not_ge hk)) h₀
    _ ≤ (16/p)^2 / (√(2*(m:ℝ)+1))^3 + a := by
      rw [bin_sum, one_mul]
      exact add_le_add ((bin_lower_tail m hp hp').trans (exp_le_bin m hp hp')) le_rfl
    _ = _ := by rw [binCost, add_div]

end GraphClustering.PairCount.Paper
end
