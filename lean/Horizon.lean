module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The scales and the Gaussian time at the last order in Appendix I. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
open Filter Topology

namespace GraphClustering

/-- The cutoff J(T) from (11). The natural floor gives zero for a negative argument. -/
noncomputable def boundaryHorizon (T : ℝ) : ℕ :=
  ⌊(T - T ^ (1 / 4 : ℝ)) / Real.log 2⌋₊

/-- The Gaussian time tⱼ in (68), including t₀ = 0. -/
noncomputable def cycleTime (m j : ℕ) : ℝ :=
  (m : ℝ) * ∑ k ∈ Finset.Icc 3 ((4 : ℕ) ^ j), 1 / (2 * (k : ℝ))

/-- The last log scale divided by T tends to one. -/
theorem boundaryHorizon_scale_tendsto {T : ℕ → ℝ} (hT : Tendsto T atTop atTop) :
    Tendsto (fun n => (boundaryHorizon (T n) : ℝ) * Real.log 2 / T n) atTop (𝓝 1) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hquarter : Tendsto (fun n => T n ^ (1 / 4 : ℝ) / T n) atTop (𝓝 0) := by
    apply ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp hT).congr'
    filter_upwards [hT.eventually (eventually_gt_atTop 0)] with n hn
    simp only [Function.comp_apply, ← Real.rpow_sub_one hn.ne']
    norm_num
  have hsmall : Tendsto (fun n => Real.log 2 / T n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hT
  have hlower : Tendsto (fun n => (T n - T n ^ (1 / 4 : ℝ) - Real.log 2) / T n)
      atTop (𝓝 1) := by
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub hquarter).sub hsmall
    rw [sub_zero, sub_zero] at h
    apply h.congr'
    filter_upwards [hT.eventually (eventually_gt_atTop 0)] with n hn
    rw [sub_div, sub_div, div_self hn.ne']
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds
  · filter_upwards [hT.eventually (eventually_gt_atTop 0)] with n hn
    apply div_le_div_of_nonneg_right _ hn.le
    have h := (div_lt_iff₀ hlog).mp
      (Nat.lt_floor_add_one ((T n - T n ^ (1 / 4 : ℝ)) / Real.log 2))
    unfold boundaryHorizon
    linarith
  · filter_upwards [hT.eventually (eventually_ge_atTop 1)] with n hn
    have hpow := Real.rpow_le_self_of_one_le hn (by norm_num : (1 / 4 : ℝ) ≤ 1)
    have h := (le_div_iff₀ hlog).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr hpow) hlog.le))
    rw [div_le_iff₀ (zero_lt_one.trans_le hn), one_mul]
    exact h.trans (sub_le_self _ (Real.rpow_nonneg (zero_le_one.trans hn) _))

private theorem log_step {x : ℝ} (hx : 0 < x) :
    1 / (2 * (x + 1)) ≤ Real.log (x + 1) / 2 - Real.log x / 2 ∧
    Real.log (x + 1) / 2 - Real.log x / 2 ≤ 1 / (2 * x) := by
  have hp : 0 < x + 1 := by positivity
  have hdiv := div_pos hp hx
  have hu := Real.log_le_sub_one_of_pos hdiv
  have hl := Real.one_sub_inv_le_log_of_pos hdiv
  rw [Real.log_div hp.ne' hx.ne'] at hu hl
  rw [inv_div] at hl
  constructor
  · have heq : 1 / (2 * (x + 1)) = (1 - x / (x + 1)) / 2 := by
      field_simp
      ring
    linarith
  · have heq : 1 / (2 * x) = ((x + 1) / x - 1) / 2 := by
      field_simp
      ring
    linarith

private theorem half_harmonic_bounds (N : ℕ) (hN : 2 ≤ N) :
    Real.log ((N : ℝ) + 1) / 2 - 1 ≤ ∑ k ∈ Finset.Icc 3 N, 1 / (2 * (k : ℝ)) ∧
    (∑ k ∈ Finset.Icc 3 N, 1 / (2 * (k : ℝ))) ≤ Real.log N / 2 := by
  induction N, hN using Nat.le_induction with
  | base =>
    rw [Finset.Icc_eq_empty_of_lt (by decide : 2 < 3), Finset.sum_empty, Nat.cast_ofNat]
    constructor
    · have hb := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
      norm_num at hb ⊢
      linarith
    · exact div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)
  | succ n hn ih =>
    have hp : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    rw [Finset.sum_Icc_succ_top (by omega : 3 ≤ n + 1), Nat.cast_add_one]
    constructor
    · linarith [ih.1, (log_step (show 0 < (n : ℝ) + 1 by positivity)).2]
    · linarith [ih.2, (log_step hp).1]

/-- At every scale the discrepancy between tⱼ and m sⱼ is at most m. -/
theorem cycleTime_bounds (m j : ℕ) :
    (m : ℝ) * ((j : ℝ) * Real.log 2) - m ≤ cycleTime m j ∧
    cycleTime m j ≤ (m : ℝ) * ((j : ℝ) * Real.log 2) := by
  by_cases hj : j = 0
  · subst j
    simp [cycleTime]
  have hN : 2 ≤ (4 : ℕ) ^ j := by
    have h : (4 : ℕ) ^ 1 ≤ 4 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hlog : Real.log ((↑((4 : ℕ) ^ j)) : ℝ) / 2 = (j : ℝ) * Real.log 2 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.log_pow, Nat.cast_ofNat]
    ring
  obtain ⟨hl, hu⟩ := half_harmonic_bounds _ hN
  have hp : 0 < (↑((4 : ℕ) ^ j) : ℝ) := by positivity
  have hle := Real.log_le_log hp (le_add_of_nonneg_right zero_le_one)
  unfold cycleTime
  rw [← hlog, ← mul_sub_one]
  exact ⟨mul_le_mul_of_nonneg_left (by linarith) (by positivity),
    mul_le_mul_of_nonneg_left hu (by positivity)⟩

/-- The last Gaussian time divided by T converges to the replicate count. -/
theorem cycleTime_horizon_tendsto (m : ℕ) {T : ℕ → ℝ} (hT : Tendsto T atTop atTop) :
    Tendsto (fun n => cycleTime m (boundaryHorizon (T n)) / T n) atTop (𝓝 (m : ℝ)) := by
  have hs := (boundaryHorizon_scale_tendsto hT).const_mul (m : ℝ)
  simp only [mul_one, ← mul_div_assoc] at hs
  have hl := hs.sub ((tendsto_const_nhds (x := (m : ℝ))).div_atTop hT)
  rw [sub_zero] at hl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hs
  · filter_upwards [hT.eventually (eventually_ge_atTop 0)] with n hn
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (cycleTime_bounds _ _).1 hn
  · filter_upwards [hT.eventually (eventually_ge_atTop 0)] with n hn
    exact div_le_div_of_nonneg_right (cycleTime_bounds _ _).2 hn

end GraphClustering
