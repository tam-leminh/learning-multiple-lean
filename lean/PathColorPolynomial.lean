module

public import PathColorTail
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Explicit powers of n for the exceptional graph threshold, the number
of repetitions, and the total table work in Appendix N, Step 7. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section

namespace GraphClustering.Path.Color

open Finset Filter Real
open scoped Topology

variable {n L a m b K : ℕ} {B β : ℝ}

/-- The upper bound only uses minimality of the manuscript cutoff.
If L > 1, the previous length still fails its stopping criterion. -/
def previousFails (B : ℝ) (n L : ℕ) : Prop :=
  1 < L → 1 < n * B ^ (3 * (L-1))

private theorem length_log (hB : 0 < B) (hB' : B < 1)
    (hn : 0 < n) (hlog : 1 ≤ log n) (hL : previousFails B n L) :
    (L:ℝ)+1 ≤ (2 + 1 / (-3 * log B)) * log n := by
  have hb : 0 < -3 * log B := mul_pos_of_neg_of_neg (by norm_num) (log_neg hB hB')
  have he : (L:ℝ) - 1 ≤ log n / (-3 * log B) := by
    by_cases h : 1 < L
    · have hx := log_pos (hL h)
      rw [log_mul (by positivity) (by positivity), log_pow, Nat.cast_mul,
        Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one, Nat.cast_ofNat] at hx
      rw [le_div_iff₀ hb]
      linarith only [hx]
    · exact (sub_nonpos.mpr (by exact_mod_cast le_of_not_gt h)).trans
        (div_nonneg (zero_le_one.trans hlog) hb.le)
  rw [add_mul, div_mul_eq_mul_div, one_mul]
  linarith

private theorem length_bounds (hB : 0 < B) (hB' : B < 1) (hβ : 1 ≤ β) :
    ∃ a : ℕ, ∀ᶠ n : ℕ in atTop, ∀ L, previousFails B n L →
      L+1 ≤ n ∧ 2^(L+1) ≤ n^a ∧
      exp (2*L+2) ≤ (n:ℝ)^(2*a) ∧ β^L ≤ (n:ℝ)^a := by
  let c := 2 + 1 / (-3 * log B)
  let a := ⌈max c (c * log β)⌉₊
  have ha : max c (c * log β) ≤ (a:ℝ) := Nat.le_ceil _
  have ht : Tendsto (fun n : ℕ => log n / n) atTop (𝓝 (0:ℝ)) := by
    simpa only [Function.comp_def, pow_one, one_mul, add_zero] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  have hc := ht.const_mul c
  rw [mul_zero] at hc
  refine ⟨a, ?_⟩
  filter_upwards [eventually_gt_atTop 0, hc.eventually (ge_mem_nhds zero_lt_one),
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
      (eventually_ge_atTop 1)] with n hn hsmall hlog
  intro L hL
  have hn' : 0 < (n:ℝ) := by positivity
  have h₁ : 1 ≤ log n := hlog
  have h₂ := zero_le_one.trans h₁
  have h : (L:ℝ)+1 ≤ c * log n := length_log hB hB' hn h₁ hL
  have hexp : exp (L+1) ≤ (n:ℝ)^a := by
    rw [← exp_log hn', ← exp_natCast_mul, exp_le_exp]
    exact h.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans ha) h₂)
  refine ⟨?_, ?_, ?_, ?_⟩
  · change c * (log n / n) ≤ 1 at hsmall
    rw [← mul_div_assoc, div_le_one hn'] at hsmall
    exact_mod_cast h.trans hsmall
  · have he : (2:ℝ)^(L+1) ≤ (n:ℝ)^a := by
      apply le_trans _ hexp
      rw [show (L:ℝ)+1 = ((L+1:ℕ):ℝ)*1 by simp, exp_natCast_mul]
      exact pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp (1:ℝ)]) _
    exact_mod_cast he
  · rw [show (2:ℝ)*L+2 = (L+1:ℝ)+(L+1:ℝ) by ring, exp_add, two_mul, pow_add]
    exact mul_self_le_mul_self (exp_pos _).le hexp
  · have hβ' := zero_lt_one.trans_le hβ
    rw [← log_le_log_iff (by positivity) (by positivity), log_pow, log_pow]
    apply le_trans (mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_right zero_le_one).trans h) (log_nonneg hβ))
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans ha) h₂

/-- Work across all repetitions and lengths, including one addition and
at most one division per entry per repetition for the running averages. -/
def totalWork (W : Mat n) (C : Draws n L K) : ℕ :=
  ∑ k, ∑ i, (work W (C k i) + 2*n^2)

theorem totalWork_bound (W : Mat n) (C : Draws n L (n^K))
    (hL : L+1 ≤ n) (ha : 2^(L+1) ≤ n^a) :
    totalWork W C ≤ 11 * n^(K + a + 5) := by
  have hn : 0 < n := by omega
  have hx (k : Fin L) (i : Fin (n^K)) : work W (C k i) + 2*n^2 ≤ 11 * n^4 * n^a := by
    have hk : k.val+1+1 ≤ n := by omega
    have hp := (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show k.val+1+1 ≤ L+1 by omega)).trans ha
    have hsmall : n^2 ≤ n^4 * n^a :=
      (Nat.pow_le_pow_right hn (by decide : 2 ≤ 4)).trans
        (Nat.le_mul_of_pos_right _ (by positivity))
    exact (Nat.add_le_add ((work_bound W (C k i)).trans
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ hk) hp))
      (Nat.mul_le_mul_left 2 hsmall)).trans_eq (by ring)
  calc
    _ ≤ ∑ _k : Fin L, ∑ _i : Fin (n^K), 11*n^4*n^a :=
      sum_le_sum fun k _ => sum_le_sum fun i _ => hx k i
    _ = L * (n^K * (11*n^4*n^a)) := by simp
    _ ≤ n * (n^K * (11*n^4*n^a)) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by rw [pow_add, pow_add]; ring

private theorem threshold_rate (hn : 0 < n) (hL : L+1 ≤ n) (hβ : 1 ≤ β)
    (ha : β^L ≤ (n:ℝ)^a) (m : ℕ) :
    (L:ℝ) * (n * β^L) / (n:ℝ)^(2+a+m) ≤ ((n:ℝ)^m)⁻¹ := by
  have hl : (L:ℝ) ≤ n := by exact_mod_cast (show L ≤ n by omega)
  have hb := zero_lt_one.trans_le hβ
  refine (div_le_div_of_nonneg_right (mul_le_mul hl
    (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg n)) (by positivity)
    (Nat.cast_nonneg _)) (by positivity)).trans_eq ?_
  rw [pow_add, pow_add]
  field_simp

private theorem sample_rate (hn : 0 < n) (hL : L+1 ≤ n)
    (ha : exp (2*L+2) ≤ (n:ℝ)^(2*a)) (b m : ℕ) :
    (L:ℝ)^2 * (((n:ℝ)^b)^2 * exp (2*L+2) / ((n^(2*b+2*a+10+m) : ℕ) : ℝ)) /
      (((n:ℝ)^4)⁻¹)^2 ≤ ((n:ℝ)^m)⁻¹ := by
  have hl : (L:ℝ) ≤ n := by exact_mod_cast (show L ≤ n by omega)
  rw [Nat.cast_pow]
  refine (div_le_div_of_nonneg_right (mul_le_mul
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hl 2)
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha (sq_nonneg _)) (by positivity))
    (by positivity) (sq_nonneg _)) (sq_nonneg _)).trans_eq ?_
  rw [pow_add, pow_add, pow_add, two_mul b, pow_add]
  field_simp

open scoped Classical in
/-- With polynomially many independent colorings, outside an exceptional
graph event of probability at most n⁻ᴹ, every choice of the fitted
parameter and auxiliary propensities admits the same conditional bound
on failure to attain n⁻⁴ Frobenius accuracy uniformly for |t| ≤ 1. -/
theorem polynomial_approximation {δ : ℝ} (hδ : 0 < δ)
    (R : ℝ) (hB : 0 < B) (hB' : B < 1) (M : ℝ) :
    ∃ b K P : ℕ, ∀ᶠ n : ℕ in atTop, ∀ L, previousFails B n L →
      (∀ (ℓ : ℕ) (η : Degree.Param ℓ) (τ : ℝ), Degree.InBox δ R η → |τ| ≤ 1 →
        Degree.graphAvg (n := n) η τ (fun g =>
          if bad L (R^2/δ) ((n:ℝ)^b) g then 1 else 0) ≤ (n:ℝ)^(-M)) ∧
      (∀ (g : Degree.Graph n), Upper g → ¬bad L (R^2/δ) ((n:ℝ)^b) g →
        ∀ (ℓ : ℕ) (θ : Degree.Param ℓ), Degree.InBox δ R θ → ∀ J : Fin n → Fin ℓ,
          avg (fun C : Draws n L (n^K) =>
            if ∃ t, |t| ≤ 1 ∧ ((n:ℝ)^4)⁻¹ < pathError (fromGraph θ g J) C t
            then 1 else 0) ≤ (n:ℝ)^(-M)) ∧
      (∀ W : Mat n, ∀ C : Draws n L (n^K), totalWork W C ≤ 11*n^P) := by
  let m := ⌈M⌉₊
  let β := base δ R (R^2/δ)
  have hβ : 1 ≤ β := by
    unfold β base
    exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  obtain ⟨a,ha⟩ := length_bounds hB hB' hβ
  let b := 2+a+m
  let K := 2*b+2*a+10+m
  refine ⟨b,K,K+a+5,?_⟩
  filter_upwards [ha, eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (2*R^2/δ))]
    with n h hn hc
  intro L hL
  obtain ⟨hl,hpow,hexp,hbase⟩ := h L hL
  have hr : ((n:ℝ)^m)⁻¹ ≤ (n:ℝ)^(-M) := by
    rw [← rpow_natCast, ← rpow_neg (Nat.cast_nonneg _)]
    exact rpow_le_rpow_of_exponent_le (by exact_mod_cast hn)
      (neg_le_neg (Nat.le_ceil _))
  refine ⟨?_,?_,fun W C => totalWork_bound W C hl hpow⟩
  · intro ℓ η τ hη ht
    exact (graph_tail hδ hη ht hn hc (by positivity) (by positivity) L).trans
      ((threshold_rate hn hl hβ hbase m).trans hr)
  · intro g hg hgood ℓ θ hθ J
    exact (fitted_tail hg hδ hθ J hgood (by positivity) (by positivity)).trans
      ((sample_rate hn hl hexp b m).trans hr)

end GraphClustering.Path.Color
end
