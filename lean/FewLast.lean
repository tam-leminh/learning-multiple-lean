module

public import FewSlope

/-! Allow the positive excess in the last ball of (18) along arbitrary critical sequences. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Replicate GraphClustering.Interval
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Few

variable {m n d j p : ℕ} {L b A c₀ l r V C ξ : ℝ} {levels ε : ℕ → ℝ}


theorem decay (hmd : m < 2*d) (L : ℝ) {T : ℕ → ℝ} (hT : Tendsto T atTop atTop) :
    Tendsto (fun n => lastTerm m d (boundaryHorizon (T n)) (T n)
      (L + slope m d * s (boundaryHorizon (T n))) (slope m d * T n)) atTop (𝓝 0) := by
  have hs : Tendsto (fun n => s (boundaryHorizon (T n)) / T n) atTop (𝓝 1) :=
    boundaryHorizon_scale_tendsto hT
  have ht := cycleTime_horizon_tendsto m hT
  let ζ := ((d : ℝ) - m / 2) / 4
  have hlog : Tendsto (fun n => log (1 + T n) / T n) atTop (𝓝 0) := by
    have hshift : Tendsto (fun n => 1 + T n) atTop atTop :=
      tendsto_atTop_mono (fun n => le_add_of_nonneg_left zero_le_one) hT
    refine ((Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
      hshift).congr' ?_
    filter_upwards with n
    simp only [Function.comp_apply, pow_one, one_mul, show 1 + T n + -1 = T n by ring]
  -- Divide the logarithm of the whole term by T. Its limit after adding ζ T is −2ζ.
  have hm : Tendsto (fun _ : ℕ => (m : ℝ)) atTop (𝓝 (m : ℝ)) := tendsto_const_nhds
  have hz : Tendsto (fun _ : ℕ => ζ) atTop (𝓝 ζ) := tendsto_const_nhds
  have hscaled := ( (hlog.const_mul (m : ℝ)).add (((hm.sub (ht.div_const 2)).sub
    (hs.const_mul (d : ℝ))).add ((hT.const_div_atTop L).add (hs.const_mul ζ)))).add hz
  have hneg : (m : ℝ) * 0 + (m - (m : ℝ) / 2 - d * 1 + (0 + ζ * 1)) + ζ < 0 := by
    have hgap : (m : ℝ) < 2 * d := by exact_mod_cast hmd
    unfold ζ
    linarith
  refine (Real.tendsto_exp_atBot.comp (hscaled.neg_mul_atTop hneg hT)).congr' ?_
  filter_upwards [hT.eventually (eventually_gt_atTop 0)] with n hn
  simp only [Function.comp_apply, lastTerm, ζ, slope]
  rw [show (1 + T n) ^ m = exp ((m : ℝ) * log (1 + T n)) by
    rw [Real.exp_natCast_mul, Real.exp_log (by positivity)], ← Real.exp_add, ← Real.exp_add]
  congr 1
  field_simp

theorem last_vanish (h : m < 2*d) (hl : Tendsto levels atTop (𝓝 1)) (L : ℝ)
    (hc : 6 * ((m*b/2)*A^2) * c₀^(1/3:ℝ) ≤ slope m d) :
    Tendsto (fun n => lastTerm m d (last (levels n) n) (clock (levels n) n)
      (shellBarrier m d L (last (levels n) n)) (surcharge m n b A c₀ (levels n)))
        atTop (𝓝 0) := by
  have ht := clock_inf hl
  have he := ht.eventually (eventually_ge_atTop 16)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (decay h L ht) ?_ ?_
  · filter_upwards [he] with n hn
    exact (last_pos _ _ _ (by linarith) _ _).le
  filter_upwards [he,eventually_gt_atTop 0] with n hn hn'
  have hj := last_ge hn
  have hw : 0 ≤ clock (levels n) n := by linarith
  rw [shellBarrier,ite_eq_right (by omega)]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (charge_le h hn' hw hc))
    (by positivity)

theorem inv_square : Tendsto (fun n : ℕ => ((n:ℝ)^2)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
    tendsto_natCast_atTop_atTop)

theorem upper_vanish (t : Probe.Design b (probeTolerance r)) (h : m < 2*d)
    (hl : Tendsto levels atTop (𝓝 1)) (hL : 1 ≤ L)
    (hc : 6 * ((m*b/2)*A^2) * c₀^(1/3:ℝ) ≤ slope m d) (V C : ℝ)
    (he : ∀ n, 0 < ε n) (he' : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => upper t m n d V A C (levels n) c₀ (ε n) (shellBarrier m d L))
      atTop (𝓝 0) := by
  have hs := shellSum_tendsto_zero h (zero_le_one.trans hL) (fun n => (he n).le)
    he' (fun n => last (levels n) n)
  have ha := (((hs.add (last_vanish h hl L hc)).add inv_square).const_mul (constant t m V A C))
  rw [add_zero,add_zero,mul_zero] at ha
  exact ha

end GraphClustering.Few
end
