module

public import Degree
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.FieldSimp

/-!
Appendix N, Lean Lemma 17, Steps 2 and 3. Compare each binomial degree
probability with its Poisson limit, uniformly over bounded rates.
-/

@[expose] public section
noncomputable section

namespace GraphClustering.Degree

private theorem power_difference {a b : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hb : 0 ≤ b) (hb' : b ≤ 1) (k : ℕ) :
    |a^k - b^k| ≤ |a - b| * k := by
  refine (abs_pow_sub_pow_le a b k).trans ?_
  apply mul_le_of_le_one_right (by positivity)
  apply pow_le_one₀ (by positivity)
  rw [abs_of_nonneg ha, abs_of_nonneg hb]
  exact max_le ha' hb'

private theorem no_hit {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (k : ℕ) :
    |(1-x)^k - 1| ≤ x * k := by
  simpa only [one_pow, sub_sub_cancel_left, abs_neg, abs_of_nonneg hx] using
    power_difference (sub_nonneg.mpr hx') (sub_le_self 1 hx) zero_le_one le_rfl k

/-- The arithmetic approximation to the exponential in Step 3. Taking
the exponent to be the Jth power of the sample size gives order n⁻ᴶ. -/
theorem exp_approximation {n : ℕ} {y : ℝ} (hn : 0 < n) (hy : 0 ≤ y) (hyn : y ≤ n) :
    |(1-y/n)^n - Real.exp (-y)| ≤ y^2 / n := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have h0 : 0 ≤ y/n := by positivity
  have h1 : y/n ≤ 1 := (div_le_one hn').mpr hyn
  have h2 : |1-y/n - Real.exp (-(y/n))| ≤ (y/n)^2 := by
    rw [abs_sub_comm, ← sub_add, ← sub_neg_eq_add]
    simpa only [neg_sq] using Real.abs_exp_sub_one_sub_id_le
      (show |-(y/n)| ≤ 1 by rwa [abs_neg, abs_of_nonneg h0])
  calc
    _ = |(1-y/n)^n - Real.exp (-(y/n))^n| := by
      rw [← Real.exp_natCast_mul, mul_neg, mul_comm _ (y / n), div_mul_cancel₀ _ hn'.ne']
    _ ≤ |1-y/n - Real.exp (-(y/n))| * n :=
      power_difference (sub_nonneg.mpr h1) (sub_le_self _ h0)
        (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr h0)) n
    _ ≤ (y/n)^2 * n := mul_le_mul_of_nonneg_right h2 hn'.le
    _ = _ := by field_simp

private theorem coefficient_bias {n k : ℕ} (hn : 0 < n) (hk : k < n) :
    |((n-1).descFactorial k : ℝ)/(n:ℝ)^k - 1| ≤ (k:ℝ)^2 / n := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hk' : (k:ℝ) ≤ n := by exact_mod_cast hk.le
  have lo : (1-(k:ℝ)/n)^k ≤ ((n-1).descFactorial k : ℝ) / (n:ℝ)^k := by
    rw [← div_self hn'.ne', ← sub_div, div_pow]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h := Nat.pow_sub_le_descFactorial (n-1) k
    rw [Nat.sub_add_cancel hn] at h
    rw [← Nat.cast_sub hk.le]
    exact_mod_cast h
  have up : ((n-1).descFactorial k : ℝ) / (n:ℝ)^k ≤ 1 := by
    apply (div_le_one (by positivity)).mpr
    exact_mod_cast (Nat.descFactorial_le_pow (n-1) k).trans
      (Nat.pow_le_pow_left (Nat.sub_le n 1) k)
  rw [abs_of_nonpos (sub_nonpos.mpr up)]
  have h := no_hit (div_nonneg (Nat.cast_nonneg k (α := ℝ)) hn'.le)
    ((div_le_one hn').mpr hk') k
  calc
    _ ≤ |(1 - (k:ℝ)/n)^k - 1| := by
      linarith only [lo, neg_le_abs ((1-(k:ℝ)/n)^k - 1)]
    _ ≤ (k:ℝ)/n * k := h
    _ = (k:ℝ)^2/n := by ring

private theorem missing_trials {n k : ℕ} (hk : k < n) {x : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ 1) :
    |(1-x)^(n-1-k) - (1-x)^n| ≤ x*((k:ℝ)+1) := by
  have h0 : 0 ≤ 1 - x := sub_nonneg.mpr hx'
  have h1 := pow_le_one₀ (n := n-1-k) h0 (sub_le_self 1 hx)
  have e : (1-x)^n = (1-x)^(n-1-k) * (1-x)^(k+1) := by
    rw [← pow_add, show n - 1 - k + (k + 1) = n by omega]
  rw [e, abs_sub_comm, ← mul_sub_one, abs_mul, abs_of_nonneg (pow_nonneg h0 _)]
  apply (mul_le_of_le_one_left (abs_nonneg _) h1).trans
  simpa only [Nat.cast_add, Nat.cast_one] using no_hit hx hx' (k+1)

/-- A summable coefficient bounding the degree approximation error. -/
def biasConst (R : ℝ) (k : ℕ) : ℝ :=
  R^k / k.factorial * ((k:ℝ)^2 + R*((k:ℝ)+1) + R^2)

/-- For each fixed degree k, the approximation is uniform in the rate y. -/
theorem binomial_bias {R y : ℝ} {n k : ℕ} (hn : 0 < n) (hk : k < n)
    (hy : 0 ≤ y) (hyR : y ≤ R) (hR : R ≤ (n:ℝ)) :
    |((n-1).choose k : ℝ) * (y/n)^k * (1-y/n)^(n-1-k) - phi y k| ≤ biasConst R k / n := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hR0 := hy.trans hyR
  have hx : 0 ≤ y/n := by positivity
  have h1 : y/n ≤ 1 := (div_le_one hn').mpr (hyR.trans hR)
  have hfact : 0 < (k.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos k
  let a := ((n-1).descFactorial k : ℝ) / (n:ℝ)^k
  let b := (1-y/n)^(n-1-k)
  have hb : |b| ≤ 1 := by
    have hp := sub_nonneg.mpr h1
    exact (abs_of_nonneg (pow_nonneg hp _)).trans_le (pow_le_one₀ hp (sub_le_self _ hx))
  have ha : |a * b - b| ≤ (k:ℝ)^2/n := by
    rw [← sub_one_mul, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hb).trans (coefficient_bias hn hk)
  have huv : |a * b - Real.exp (-y)| ≤ ((k:ℝ)^2 + R*((k:ℝ)+1) + R^2)/n := by
    refine (abs_sub_le _ b _).trans ?_
    rw [add_div, add_div]
    have hmid : |b - (1-y/n)^n| ≤ R*((k:ℝ)+1)/n := by
      refine (missing_trials hk hx h1).trans ?_
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hyR (by positivity)) hn'.le
    have hexp : |(1-y/n)^n - Real.exp (-y)| ≤ R^2/n :=
      (exp_approximation hn hy (hyR.trans hR)).trans
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ hy hyR 2) hn'.le)
    linarith only [ha, hmid, hexp, abs_sub_le b ((1-y/n)^n) (Real.exp (-y))]
  calc
    _ = |y^k / k.factorial * (a*b - Real.exp (-y))| := by
      unfold a b phi
      rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, div_pow]
      congr 1
      field_simp
    _ ≤ R^k / k.factorial * (((k:ℝ)^2 + R*((k:ℝ)+1) + R^2)/n) := by
      rw [abs_mul, abs_of_nonneg (show 0 ≤ y^k/(k.factorial:ℝ) by positivity)]
      exact mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ hy hyR k)
        hfact.le) huv (abs_nonneg _) (by positivity)
    _ = _ := by rw [biasConst, mul_div_assoc]

private theorem bias_summable {R : ℝ} (hR : 0 ≤ R) : Summable (biasConst R) := by
  refine Summable.of_nonneg_of_le (fun k => by unfold biasConst; positivity) ?_
    ((Real.summable_pow_div_factorial (4*R)).mul_right (1+R+R^2))
  intro k
  have h₂ : (k:ℝ)+1 ≤ 2^k := by
    have hh : k+1 ≤ 2^k := Nat.lt_two_pow_self
    exact_mod_cast hh
  have h₄ : ((k:ℝ)+1)^2 ≤ 4^k := by
    rw [show (4:ℝ) = 2^2 by norm_num, ← pow_mul, Nat.mul_comm 2 k, pow_mul]
    exact pow_le_pow_left₀ (by positivity) h₂ 2
  have hs : (k:ℝ)^2 ≤ 4^k := by nlinarith
  have hl : (k:ℝ)+1 ≤ 4^k := by nlinarith
  have ho : (1:ℝ) ≤ 4^k := one_le_pow₀ (by norm_num)
  calc
    _ ≤ R^k / k.factorial * (4^k + R*4^k + R^2*4^k) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact add_le_add (add_le_add hs (mul_le_mul_of_nonneg_left hl hR))
        (le_mul_of_one_le_right (sq_nonneg _) ho)
    _ = _ := by rw [mul_pow]; ring

private theorem all_bias {R y : ℝ} {n k : ℕ} (hn : 0 < n)
    (hy : 0 ≤ y) (hyR : y ≤ R) (hR : R ≤ (n:ℝ)) :
    |((n-1).choose k : ℝ) * (y/n)^k * (1-y/n)^(n-1-k) - phi y k| ≤ biasConst R k / n := by
  by_cases hk : k < n
  · exact binomial_bias hn hk hy hyR hR
  have hR0 := hy.trans hyR
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hk' : (n:ℝ) ≤ k := by exact_mod_cast le_of_not_gt hk
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hfact : 0 < (k.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hnk : (n:ℝ) ≤ (k:ℝ)^2 + R*((k:ℝ)+1) + R^2 := by
    nlinarith
  rw [Nat.choose_eq_zero_of_lt (show n-1 < k by omega), Nat.cast_zero, zero_mul, zero_mul,
    zero_sub, abs_neg, phi, abs_of_nonneg (by positivity), biasConst,
    mul_div_assoc (R^k / k.factorial)]
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) ((one_le_div hn').mpr hnk))
  exact div_le_div_of_nonneg_right ((mul_le_of_le_one_left (by positivity)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hy))).trans
    (pow_le_pow_left₀ hy hyR k)) hfact.le

/-- Twice the total variation distance between the binomial and Poisson
degree laws is O(1/n), uniformly for rates in [0,R]. -/
theorem binomial_bias_l1 {R y : ℝ} {n : ℕ} (hn : 0 < n)
    (hy : 0 ≤ y) (hyR : y ≤ R) (hR : R ≤ (n:ℝ)) :
    let d := fun k : ℕ => |((n-1).choose k : ℝ) * (y/n)^k * (1-y/n)^(n-1-k) - phi y k|
    Summable d ∧ (∑' k, d k) ≤ (∑' k, biasConst R k) / n := by
  intro d
  have ht : ∀ k, d k ≤ biasConst R k / n := fun _ => all_bias hn hy hyR hR
  have hs := (bias_summable (hy.trans hyR)).div_const (n:ℝ)
  have hd := Summable.of_nonneg_of_le (fun k => abs_nonneg _) ht hs
  exact ⟨hd, (hd.tsum_le_tsum ht hs).trans_eq (tsum_div_const (f := biasConst R))⟩

end GraphClustering.Degree
end
