module

public import Horizon

/-!
Appendix E, Proposition 3, Case 2. The cutoff makes the accumulated
error in the powers of a near-unit signal small. In contrast, a signal
close to a fixed correlation below one gives a bounded geometric sum.
-/

@[expose] public section
noncomputable section

open Filter Topology

namespace GraphClustering

def testJ (n : ℕ) : ℕ := boundaryHorizon (Real.log n / 6)
def testM (n : ℕ) : ℕ := 4 ^ testJ n
def testTime (n : ℕ) : ℝ := cycleTime 1 (testJ n)
def scoreMean (n : ℕ) (s : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 3 (testM n), s^k / (2*(k:ℝ))

private theorem signal_horizon :
    Tendsto (fun n : ℕ => Real.log n / 6) atTop atTop :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const
    (by norm_num : (0 : ℝ) < 6)

theorem testTime_tendsto : Tendsto testTime atTop atTop := by
  have ht := cycleTime_horizon_tendsto 1 signal_horizon
  rw [Nat.cast_one] at ht
  refine (ht.pos_mul_atTop zero_lt_one signal_horizon).congr' ?_
  filter_upwards [signal_horizon.eventually (eventually_gt_atTop 0)] with n hn
  exact div_mul_cancel₀ _ hn.ne'

private theorem cutoff_bound (n : ℕ) (hn : 0 < n) (ht : 1 ≤ Real.log n / 6) :
    testM n * (n:ℝ)^(-(1:ℝ)/3) ≤ Real.exp (-2 * (Real.log n / 6) ^ (1 / 4 : ℝ)) := by
  let T := Real.log n / 6
  have hpow := Real.rpow_le_self_of_one_le ht (by norm_num : (1 / 4 : ℝ) ≤ 1)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hj : testJ n * Real.log 2 ≤ T - T ^ (1 / 4 : ℝ) :=
    (le_div_iff₀ hlog).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr hpow) hlog.le))
  have hM : (testM n : ℝ) = Real.exp (testJ n * (2 * Real.log 2)) := by
    rw [testM, Nat.cast_pow, Nat.cast_ofNat, show (2:ℝ) * Real.log 2 = Real.log 4 by
      rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow, Nat.cast_ofNat], Real.exp_natCast_mul,
      Real.exp_log (by norm_num)]
  rw [hM, Real.rpow_def_of_pos (by positivity), ← Real.exp_add, Real.exp_le_exp]
  unfold T at hj
  linarith only [hj]

/-- The slack in (11) absorbs every fixed power of log n, including
the seventh power needed in the hypothesis of Lemma 22. -/
theorem testM_decay (p : ℕ) :
    Tendsto (fun n : ℕ => (testM n : ℝ) * (n:ℝ)^(-(1:ℝ)/3) * (Real.log n)^p)
      atTop (𝓝 0) := by
  let x (n : ℕ) := (Real.log n / 6) ^ (1 / 4 : ℝ)
  have hx : Tendsto x atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1 / 4)).comp signal_horizon
  have he := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
    ((4:ℝ)*p) 2 (by norm_num)).comp hx).const_mul ((6:ℝ)^p)
  rw [mul_zero] at he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he ?_ ?_
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
    positivity
  filter_upwards [eventually_gt_atTop (0:ℕ),
    signal_horizon.eventually (eventually_ge_atTop 1)] with n hn ht
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have hp : (x n) ^ ((4:ℝ)*p) = (Real.log n / 6)^p := by
    unfold x
    rw [← Real.rpow_mul (by positivity), show (1/4:ℝ)*(4*p) = p by ring, Real.rpow_natCast]
  simp only [Function.comp_apply, hp]
  refine (mul_le_mul_of_nonneg_right (cutoff_bound n hn ht)
    (pow_nonneg hlog p)).trans_eq ?_
  rw [← mul_assoc, ← mul_pow, mul_div_cancel₀ _ (by norm_num : (6:ℝ) ≠ 0), mul_comm]

private theorem unit_score {n : ℕ} {s d : ℝ} (h1 : d ≤ 1)
    (hd : testM n * d ≤ 1 / 6) (hs : |s-1| ≤ d) :
    testTime n / 2 + testTime n / 3 ≤ scoreMean n s := by
  have hs' : -1 ≤ s := by linarith only [(abs_le.mp hs).1, h1]
  have hd' : 0 ≤ d := (abs_nonneg _).trans hs
  rw [show testTime n / 2 + testTime n / 3 = (5/6) * testTime n by ring]
  unfold testTime cycleTime scoreMean testM
  rw [Nat.cast_one, one_mul, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k hk
  have hk' : (k:ℝ) ≤ testM n := by exact_mod_cast (Finset.mem_Icc.mp hk).2
  have hk'' : (k:ℝ) * d ≤ 1/6 := (mul_le_mul_of_nonneg_right hk' hd').trans hd
  have hpow : (5/6:ℝ) ≤ s^k := by
    linarith only [one_add_mul_sub_le_pow hs' k, hk'',
      mul_le_mul_of_nonneg_left (abs_le.mp hs).1 (Nat.cast_nonneg k)]
  rw [← mul_div_assoc, mul_one]
  exact div_le_div_of_nonneg_right hpow (by positivity)

private theorem smaller_score (n : ℕ) {s ρ : ℝ} (hs : |s| ≤ ρ) (hρ : ρ < 1) :
    scoreMean n s ≤ (1-ρ)⁻¹ := by
  have h0 : 0 ≤ ρ := (abs_nonneg _).trans hs
  have hsum := hasSum_geometric_of_lt_one h0 hρ
  refine le_trans ?_ ((hsum.summable.sum_le_tsum (Finset.Icc 3 (testM n))
    (fun k _ => pow_nonneg h0 k)).trans_eq hsum.tsum_eq)
  apply Finset.sum_le_sum
  intro k hk
  have hk' : 1 ≤ (k:ℝ) := by
    exact_mod_cast (le_trans (by decide : 1 ≤ 3) (Finset.mem_Icc.mp hk).1)
  have hp : s^k ≤ ρ^k := (le_abs_self _).trans (by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hs _)
  exact (div_le_iff₀ (by linarith : (0:ℝ) < 2*k)).mpr
    (hp.trans (le_mul_of_one_le_right (by positivity) (by linarith)))

/-- Conditional means on opposite sides of the test threshold, separated
from it by at least one third of the comparison time. The same sample size
works for every signal s in either shrinking neighborhood. -/
theorem score_separation {r K : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (_hK : 0 < K) :
    ∀ᶠ n : ℕ in atTop, ∀ s : ℝ,
      (|s-1| ≤ K * (n:ℝ)^(-(1:ℝ)/3) →
        testTime n / 2 + testTime n / 3 ≤ scoreMean n s) ∧
      (|s-r| ≤ K * (n:ℝ)^(-(1:ℝ)/3) →
        scoreMean n s ≤ testTime n / 2 - testTime n / 3) := by
  let ρ := (1+r)/2
  have hρ : ρ < 1 := by unfold ρ; linarith
  have hrρ : 0 < ρ - r := by unfold ρ; linarith
  let d (n : ℕ) := K * (n:ℝ)^(-(1:ℝ)/3)
  have hd : Tendsto d atTop (𝓝 0) := by
    have h := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/3)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul K
    simpa only [mul_zero, Function.comp_def, neg_div, d] using h
  have hMd : Tendsto (fun n => testM n * d n) atTop (𝓝 0) := by
    simpa only [pow_zero, mul_one, one_mul, mul_zero, d, mul_assoc, mul_left_comm, mul_comm]
      using (testM_decay 0).const_mul K
  filter_upwards [hd.eventually (ge_mem_nhds hrρ),
    hMd.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/6)),
    testTime_tendsto.eventually (eventually_ge_atTop (6 * (1-ρ)⁻¹))] with n hn hm ht
  intro s
  refine ⟨unit_score (d:=d n) (by linarith only [hn, hρ, hr]) hm, ?_⟩
  intro hs
  have hsr : |s| ≤ ρ := by
    rw [abs_le]
    change |s-r| ≤ d n at hs
    constructor <;> linarith only [hr, hn, (abs_le.mp hs).1, (abs_le.mp hs).2]
  exact (smaller_score n hsr hρ).trans (by linarith only [ht])

end GraphClustering
end
