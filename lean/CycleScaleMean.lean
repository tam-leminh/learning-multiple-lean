module
public import Horizon
public import Mathlib.Analysis.SpecificLimits.Normed

/-! Conditional means at all the scales of Appendix I. -/
@[expose] public section
noncomputable section
open Finset Real
namespace GraphClustering.Cycle

def prefixMean (M : ℕ) (x : ℝ) : ℝ := ∑ k ∈ Icc 3 M, x^k / (2*(k:ℝ))

variable {M H : ℕ} {s r d : ℝ}

theorem prefixMean_one (j : ℕ) : prefixMean (4^j) 1 = cycleTime 1 j := by
  simp [prefixMean, cycleTime]

private theorem sum_error {f g : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ k ∈ Icc 3 M, f k - g k ≤ c) :
    ∑ k ∈ Icc 3 M, f k - ∑ k ∈ Icc 3 M, g k ≤ M*c := by
  rw [← sum_sub_distrib]
  apply (sum_le_card_nsmul _ _ _ hf).trans
  rw [nsmul_eq_mul, Nat.card_Icc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show M+1-3 ≤ M by omega)) hc

theorem prefixMean_lower (M : ℕ) (hs : -1 ≤ s) (hd : 0 ≤ d) (he : 1 - s ≤ d) :
    prefixMean M 1 - prefixMean M s ≤ M*(d/2) := by
  apply sum_error (by positivity)
  intro k hk
  have h : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by have := mem_Icc.mp hk; omega)
  rw [one_pow, ← sub_div, div_le_iff₀ (by positivity)]
  linarith only [one_add_mul_sub_le_pow hs k,mul_le_mul_of_nonneg_left he h.le]

private theorem upper_pow (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hs : 0 ≤ s) (he : s ≤ r+d) (hd : 0 ≤ d)
    (k : ℕ) (hkd : k*d ≤ 1) : s^k - r^k ≤ k * (d * exp 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at hkd
    have h := ih (by linarith)
    have hsk : s^k ≤ exp 1 := calc
      _ ≤ (exp d)^k := pow_le_pow_left₀ hs (by linarith [Real.add_one_le_exp d]) _
      _ ≤ _ := by rw [← Real.exp_natCast_mul, Real.exp_le_exp]; linarith
    have h₁ := mul_le_mul_of_nonneg_left he (pow_nonneg hs k)
    have h₂ := mul_le_mul_of_nonneg_right h hr
    have h₃ := mul_le_mul_of_nonneg_left hr1 (show 0 ≤ k*(d*exp 1) by positivity)
    rw [pow_succ,pow_succ,Nat.cast_succ]
    linarith only [h₁,h₂,h₃,mul_le_mul_of_nonneg_right hsk hd]

theorem prefixMean_perturb (hr : 0 ≤ r) (hr1 : r ≤ 1) (hs : 0 ≤ s)
    (he : s ≤ r + d) (hd : 0 ≤ d) (hv : M*d ≤ 1) :
    prefixMean M s - prefixMean M r ≤ exp 1 / 2 := by
  have h : (M:ℝ) * (d * exp 1 / 2) ≤ exp 1 / 2 := by
    linarith only [mul_le_mul_of_nonneg_right hv (exp_pos 1).le]
  refine le_trans (sum_error (by positivity) ?_) h
  intro k hk
  have h0 : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by have := mem_Icc.mp hk; omega)
  have h1 : (k:ℝ) ≤ M := by exact_mod_cast (mem_Icc.mp hk).2
  rw [← sub_div, div_le_iff₀ (by positivity)]
  linarith only [upper_pow hr hr1 hs he hd k ((mul_le_mul_of_nonneg_right h1 hd).trans hv)]

/-- The unshared orders cost at most four when the profiles are separated. -/
theorem prefixMean_far (hH : 0 < H) (hle : H ≤ M) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hsep : H < M → 1/8 ≤ (H:ℝ)*(1-r)) :
    prefixMean M r ≤ prefixMean H 1 + 4 := by
  have hsmall : prefixMean H r ≤ prefixMean H 1 :=
    sum_le_sum fun k _ => div_le_div_of_nonneg_right
      (pow_le_pow_left₀ hr hr1 _) (by positivity)
  rcases hle.eq_or_lt with h|h
  · subst M
    linarith
  have hH' : 0 < (H:ℝ) := by exact_mod_cast hH
  have ha := hsep h
  have hr' : r < 1 := by
    by_contra! hh
    linarith only [ha, mul_nonpos_of_nonneg_of_nonpos hH'.le (sub_nonpos.mpr hh)]
  let S := Icc 3 M \ Icc 3 H
  have ht : (∑ k ∈ S, r ^ k) ≤ (1-r)⁻¹ := by
    have hg := hasSum_geometric_of_lt_one hr hr'
    exact (hg.summable.sum_le_tsum S (fun k _ => pow_nonneg hr k)).trans_eq hg.tsum_eq
  have htail : prefixMean M r - prefixMean H r ≤ 4 := by
    unfold prefixMean
    rw [← sum_sdiff_eq_sub (show Icc 3 H ⊆ Icc 3 M from Icc_subset_Icc_right h.le)]
    calc
      _ ≤ ∑ k ∈ S, r^k / (2*(H:ℝ)) := by
        apply sum_le_sum
        intro k hk
        obtain ⟨hk,hk'⟩ := mem_sdiff.mp hk
        have hkH : H ≤ k := by simp only [mem_Icc] at hk hk'; omega
        exact div_le_div_of_nonneg_left (pow_nonneg hr _) (by positivity)
          (mul_le_mul_of_nonneg_left (by exact_mod_cast hkH) (by norm_num))
      _ ≤ (1-r)⁻¹ / (2*(H:ℝ)) := by
        simp only [div_eq_mul_inv, ← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right ht (by positivity)
      _ ≤ 4 := by
        rw [div_le_iff₀ (by positivity), ← one_div, div_le_iff₀ (sub_pos.mpr hr')]
        linarith only [ha]
  linarith

theorem prefixMean_upper (hH : 0 < H) (hle : H ≤ M) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hsep : H < M → 1/8 ≤ (H:ℝ)*(1-r)) (hs : 0 ≤ s)
    (he : s ≤ r+d) (hd : 0 ≤ d) (hv : M*d ≤ 1) :
    prefixMean M s ≤ prefixMean H 1 + (4 + exp 1 / 2) := by
  linarith only [prefixMean_far hH hle hr hr1 hsep,prefixMean_perturb hr hr1 hs he hd hv]

end GraphClustering.Cycle
end
