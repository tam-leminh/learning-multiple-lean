module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
Appendix N, Lean Lemma 18, Step 4. A scaled binomial estimate controls the
higher-order terms at once. The only martingale identity needed is the
vanishing of the linear term in the expansion.
-/

@[expose] public section
open MeasureTheory Filter Finset
namespace GraphClustering.Path

private theorem mixed_power_le {p k : ℕ} (hk : k ≤ p) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    y ^ k * x ^ (p - k) ≤ x ^ p + y ^ p := by
  rcases le_total y x with h | h
  · calc
      _ ≤ x ^ k * x ^ (p - k) := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hy h _) (by positivity)
      _ = x ^ p := by rw [← pow_add, Nat.add_sub_of_le hk]
      _ ≤ _ := le_add_of_nonneg_right (by positivity)
  · calc
      _ ≤ y ^ k * y ^ (p - k) := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hx h _) (by positivity)
      _ = y ^ p := by rw [← pow_add, Nat.add_sub_of_le hk]
      _ ≤ _ := le_add_of_nonneg_left (by positivity)

private theorem scaled_term {p k : ℕ} (hp : Even p) (hk : k ≤ p) (hk2 : 2 ≤ k)
    {T : ℝ} (hT : 1 ≤ T) (x y : ℝ) :
    T ^ 2 * (y ^ k * x ^ (p - k)) ≤ x ^ p + T ^ p * y ^ p := by
  calc
    _ ≤ T ^ 2 * (|y| ^ k * |x| ^ (p - k)) := by
      rw [← abs_pow, ← abs_pow, ← abs_mul]
      exact mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)
    _ ≤ T ^ k * (|y| ^ k * |x| ^ (p - k)) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hT hk2) (by positivity)
    _ = (T * |y|) ^ k * |x| ^ (p - k) := by rw [mul_pow, mul_assoc]
    _ ≤ |x| ^ p + (T * |y|) ^ p := mixed_power_le hk (abs_nonneg _) (by positivity)
    _ = _ := by rw [mul_pow, hp.pow_abs, hp.pow_abs]

private theorem scaled_binomial {p : ℕ} (hp : Even p) (hp0 : 0 < p)
    {T : ℝ} (hT : 1 ≤ T) (x y : ℝ) :
    T ^ 2 * (x + y) ^ p ≤
      T ^ 2 * x ^ p + (T ^ 2 * p) * (x ^ (p - 1) * y) +
      (2 : ℝ) ^ p * (x ^ p + T ^ p * y ^ p) := by
  classical
  let A := x ^ p + T ^ p * y ^ p
  have hA : 0 ≤ A := by unfold A; rw [← hp.pow_abs x, ← hp.pow_abs y]; positivity
  have hs : ∑ k ∈ range (p + 1), (p.choose k : ℝ) = 2 ^ p := by
    exact_mod_cast Nat.sum_range_choose p
  rw [add_comm x, add_pow, Finset.mul_sum]
  calc
    _ ≤ ∑ k ∈ range (p + 1),
        ((if k = 0 then T ^ 2 * x ^ p else 0) +
        (if k = 1 then (T ^ 2 * p) * (x ^ (p - 1) * y) else 0) + ↑(p.choose k) * A) := by
      apply sum_le_sum
      intro k hk
      by_cases hk0 : k = 0
      · subst k
        simp
        exact hA
      by_cases hk1 : k = 1
      · subst k
        simp only [Nat.choose_one_right, Nat.one_ne_zero, ite_false, ite_true, zero_add, pow_one]
        linarith only [mul_nonneg (Nat.cast_nonneg p) hA]
      have h := scaled_term hp (Nat.le_of_lt_succ (mem_range.mp hk)) (by omega) hT x y
      rw [ite_eq_right hk0, ite_eq_right hk1, add_zero, zero_add, ← mul_assoc, mul_comm _ (A)]
      exact mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by
      rw [sum_add_distrib, sum_add_distrib, ← sum_mul, hs]
      simp [sum_ite_eq', hp0, A]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The mixed product is integrable whenever the two p-th moments exist. -/
theorem integrable_cross_power {p : ℕ} (hp : Even p) (hp0 : 0 < p) {X Y : Ω → ℝ}
    (hx : Measurable X) (hy : Measurable Y)
    (hx' : Integrable (fun ω => X ω ^ p) μ) (hy' : Integrable (fun ω => Y ω ^ p) μ) :
    Integrable (fun ω => X ω ^ (p - 1) * Y ω) μ := by
  refine (hx'.add hy').mono' (((hx.pow_const _).mul hy).aestronglyMeasurable) ?_
  filter_upwards with ω
  change ‖X ω ^ (p - 1) * Y ω‖ ≤ X ω ^ p + Y ω ^ p
  rw [Real.norm_eq_abs, abs_mul, abs_pow, mul_comm, ← hp.pow_abs (X ω), ← hp.pow_abs (Y ω)]
  simpa only [pow_one, abs_abs] using mixed_power_le hp0 (abs_nonneg (X ω)) (abs_nonneg (Y ω))

private theorem moment_step {p : ℕ} (hp : Even p) (hp0 : 0 < p)
    {T : ℝ} (hT : 1 ≤ T) {X Y : Ω → ℝ}
    (hx : Measurable X) (hy : Measurable Y)
    (hxp : Integrable (fun ω => X ω ^ p) μ) (hyp : Integrable (fun ω => Y ω ^ p) μ)
    (hd : Integrable (fun ω => (Y ω - X ω) ^ p) μ)
    (hzero : (∫ ω, X ω ^ (p - 1) * (Y ω - X ω) ∂μ) = 0) :
    T ^ 2 * (∫ ω, Y ω ^ p ∂μ) ≤ T ^ 2 * (∫ ω, X ω ^ p ∂μ) +
      (2 : ℝ) ^ p * ((∫ ω, X ω ^ p ∂μ) + T ^ p * (∫ ω, (Y ω - X ω) ^ p ∂μ)) := by
  have hc := integrable_cross_power hp hp0 hx (hy.sub hx) hxp hd
  have h₁ := hxp.const_mul (T ^ 2)
  have h₂ := hc.const_mul (T ^ 2 * p)
  have h₃ := (hxp.add (hd.const_mul (T ^ p))).const_mul ((2 : ℝ) ^ p)
  have h := integral_mono (hyp.const_mul (T ^ 2)) ((h₁.add h₂).add h₃) (by
    intro ω
    have ht := scaled_binomial hp hp0 hT (X ω) (Y ω - X ω)
    rw [show X ω + (Y ω - X ω) = Y ω by ring] at ht
    exact ht)
  rw [integral_add' (h₁.add h₂) h₃, integral_add' h₁ h₂] at h
  simp only [integral_const_mul, integral_add' hxp (hd.const_mul _),
    Pi.sub_apply, hzero, mul_zero, add_zero] at h
  exact h

/-- A finite martingale starting at zero. It suffices to check orthogonality
of each increment to the preceding value raised to the power 2b − 1.
M is a common upper bound for the 2b-th moments of the increments. -/
theorem martingale_even_moment {b n : ℕ} (hb : 0 < b) (hn : 0 < n)
    (H : ℕ → Ω → ℝ) (h0 : ∀ x, H 0 x = 0) (hm : ∀ i, Measurable (H i))
    (hint : ∀ i, Integrable (fun ω => H i ω ^ (2*b)) μ)
    (hd : ∀ i < n, Integrable (fun ω => (H (i+1) ω - H i ω) ^ (2*b)) μ)
    (hzero : ∀ i < n, (∫ ω, H i ω ^ (2*b-1) * (H (i+1) ω - H i ω) ∂μ) = 0)
    {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ i < n, (∫ ω, (H (i+1) ω - H i ω) ^ (2*b) ∂μ) ≤ M) :
    (∫ ω, H n ω ^ (2*b) ∂μ) ≤ (2 * (2:ℝ) ^ (2*b)) ^ b * (n:ℝ) ^ b * M := by
  let p := 2*b
  let K := (2 : ℝ) ^ p
  let T := Real.sqrt (2 * (n:ℝ) * K)
  let U (i : ℕ) := ∫ ω, H i ω ^ p ∂μ
  let B := T ^ p * M
  have hp : 0 < p := by unfold p; omega
  have he : Even p := even_two.mul_right b
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hK : 1 ≤ K := one_le_pow₀ (by norm_num)
  have hK' := zero_lt_one.trans_le hK
  have hT : 1 ≤ T := Real.one_le_sqrt.mpr (one_le_mul_of_one_le_of_one_le
    (by have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        linarith) hK)
  have hT2 : T ^ 2 = 2 * (n:ℝ) * K := Real.sq_sqrt (by positivity)
  have hB : 0 ≤ B := by unfold B; positivity
  have hrec (i : ℕ) (hi : i ≤ n) : (n:ℝ) * U i ≤ (i:ℝ) * B := by
    induction i with
    | zero => simp [U, h0, hp.ne']
    | succ i ih =>
      have hi' : i < n := hi
      have hprev := ih hi'.le
      have hprev' : U i ≤ B := (mul_le_mul_iff_right₀ hn').mp
        (hprev.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hi'.le) hB))
      have hs := moment_step he hp hT (hm i) (hm (i+1)) (hint i) (hint (i+1))
        (hd i hi') (hzero i hi')
      have hinc : T ^ 2 * U (i+1) ≤ T ^ 2 * U i + K * (B + B) :=
        hs.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (add_le_add hprev' (mul_le_mul_of_nonneg_left (hbound i hi') (by positivity))) hK'.le))
      rw [hT2] at hinc
      have hstep : (n:ℝ) * U (i+1) ≤ (n:ℝ) * U i + B := by
        apply (mul_le_mul_iff_right₀ hK').mp
        linarith only [hinc]
      push_cast
      linarith only [hstep, hprev]
  have hlast : U n ≤ B := (mul_le_mul_iff_right₀ hn').mp (hrec n le_rfl)
  apply hlast.trans_eq
  unfold B p
  rw [pow_mul, hT2, show 2 * (n:ℝ) * K = 2 * K * n by ring, mul_pow (2 * K)]

end GraphClustering.Path
