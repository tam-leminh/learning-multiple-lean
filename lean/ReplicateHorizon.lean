module

public import ReplicateScales

/-! Uniform control of every score prefix up to the last dyadic scale. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Probe GraphClustering.Angular GraphClustering.Cycle
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Replicate

variable {m n p : ℕ}
variable {l A C D c₀ : ℝ} {levels : ℕ → ℝ}
variable {s T b E e : ℝ} {j : ℕ}

theorem quarter_diff (hs : 1 ≤ s) (ht : s ≤ T) :
    s - s^(1/4:ℝ) ≤ T - T^(1/4:ℝ) := by
  have hp : 0 < s := by linarith
  have hu : 0 < T := hp.trans_le ht
  have h1 := Real.rpow_le_self_of_one_le hs (by norm_num : (1/4:ℝ) ≤ 1)
  have h2 := Real.rpow_le_self_of_one_le ((one_le_div hp).mpr ht) (by norm_num : (1/4:ℝ) ≤ 1)
  have h3 : 0 ≤ T/s-1 := sub_nonneg.mpr ((one_le_div hp).mpr ht)
  have h4 := mul_le_mul_of_nonneg_left (sub_le_sub_right h2 1)
    (show 0 ≤ s^(1/4:ℝ) by positivity)
  have h5 := h4.trans (mul_le_mul_of_nonneg_right h1 h3)
  rw [mul_sub,mul_sub,Real.div_rpow hu.le hp.le,mul_div_cancel₀ _ (by positivity),
    mul_div_cancel₀ _ hp.ne'] at h5
  linarith

theorem last_search (hn : 0 < n) (ht : 1 ≤ clock l n) : last l n ≤ searchHorizon n := by
  apply Nat.floor_mono
  exact div_le_div_of_nonneg_right (quarter_diff ht ((clock_bound hn l).trans
    (roundedTime_bounds n).1)) (log_pos (by norm_num)).le

theorem last_scale (ht : 1 ≤ clock l n) :
    (last l n : ℝ) * log 2 ≤ clock l n := by
  have hp := Real.rpow_le_self_of_one_le ht (by norm_num : (1/4:ℝ) ≤ 1)
  have hl := log_pos (by norm_num : (1:ℝ) < 2)
  have hh : 0 ≤ clock l n := by linarith
  exact ((le_div_iff₀ hl).mp (Nat.floor_le
    (div_nonneg (sub_nonneg.mpr hp) hl.le))).trans (sub_le_self _ (by positivity))

theorem last_ge (ht : 16 ≤ clock l n) : 1 ≤ last l n := by
  apply Nat.le_floor
  rw [Nat.cast_one,le_div_iff₀ (log_pos (by norm_num)),one_mul]
  refine le_trans ?_ (quarter_diff (by norm_num : (1:ℝ) ≤ 16) ht)
  have he : (16:ℝ)^(1/4:ℝ) = 2 := by
    rw [show (16:ℝ) = 2^4 by norm_num,← Real.rpow_natCast_mul (by norm_num : 0 ≤ (2:ℝ))]
    norm_num
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem score_size (hn : 0 < n) (ht : 1 ≤ clock l n) (hj : j ≤ last l n)
    (hb : 0 ≤ b) {k : ℝ} (hk : |k| ≤ b*clock l n) :
    cycleTime m j + |k| ≤ (m+b)*log n := by
  have hl := log_pos (by norm_num : (1:ℝ) < 2)
  have hh := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj : (j:ℝ) ≤ last l n) hl.le).trans
    (last_scale ht)
  have hu : clock l n ≤ log n := by linarith [clock_bound hn l]
  rw [add_mul]
  exact add_le_add ((cycleTime_bounds m j).2.trans
    (mul_le_mul_of_nonneg_left (hh.trans hu) (Nat.cast_nonneg _)))
      (hk.trans (mul_le_mul_of_nonneg_left hu hb))

theorem small_at_last (hl : Tendsto levels atTop (𝓝 1)) (C : ℝ) :
    Tendsto (fun n => (4:ℝ)^(last (levels n) n) * (C * log n * Path.scale n)) atTop (𝓝 0) := by
  have ht := (testM_decay 1).const_mul |C|
  rw [mul_zero] at ht
  apply squeeze_zero_norm' _ ht
  filter_upwards [eventually_gt_atTop 0,(clock_inf hl).eventually (eventually_ge_atTop 1)]
    with n hn hT
  have hj : last (levels n) n ≤ testJ n :=
    Nat.floor_mono (div_le_div_of_nonneg_right (quarter_diff hT (clock_bound hn _))
      (log_pos (by norm_num)).le)
  have h0 := scale_pos hn
  have h1 := log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (4:ℝ)^last (levels n) n),
    abs_mul,abs_mul,abs_of_nonneg h1,abs_of_pos h0,pow_one]
  refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4)
    hj) (by positivity : 0 ≤ |C| * log n * Path.scale n)) ?_
  simp only [testM,Path.scale,Nat.cast_pow,Nat.cast_ofNat,neg_div]
  exact le_of_eq (by ring)

theorem positive_excess (hl : Critical levels c₀) (hc : 0 < c₀) (hc' : c₀ ≤ 1) :
    ∀ᶠ n in atTop, max (levels n-1) 0 ≤ rho n := by
  filter_upwards [hl.2,eventually_ge_atTop 1,log_inf.eventually (eventually_ge_atTop 1)]
    with n h hn hlog
  exact (supercritical hn hc h).trans (mul_le_of_le_one_left
    ((scale_pos hn).le.trans (scale_le_rho hlog)) (excess_range hc hc').2)

theorem excess_budget (h1 : 1 ≤ log n) (he : e ≤ E*Path.scale n)
    (hE : 0 ≤ E) (hC : E+1 ≤ C) (hl : max (l-1) 0 ≤ rho n) :
    e + max (l-1) 0 ≤ C * log n * Path.scale n := by
  have hs : 0 ≤ Path.scale n := by unfold Path.scale; positivity
  have hu := (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hE h1) hs)
  have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (zero_le_one.trans h1)) hs
  linarith only [hh,hu,he,hl,rho_le h1]

theorem drift_all (hl : Tendsto levels atTop (𝓝 1)) (C : ℝ) :
    ∀ᶠ n in atTop, ∀ e : ℝ, e + max (levels n-1) 0 ≤ C * log n * Path.scale n →
      ∀ j ≤ last (levels n) n, (4:ℝ)^j * (e+|1-levels n|) ≤ 1 := by
  filter_upwards [eventually_gt_atTop 0,(small_at_last hl C).eventually_le_const
      (by norm_num : (0:ℝ) < 1/2),
    (ScaleData.deficit_decay (clock_inf hl)).eventually_le_const (by norm_num : (0:ℝ) < 1/2)]
    with n hn hs ht
  intro e he j hj
  have hu : e + |1-levels n| ≤ C*log n*Path.scale n + exp (-2*clock (levels n) n) := by
    rw [clock_id hn]
    have h1 := (le_max_left (1-levels n) 0).trans
      (show max (1-levels n) 0 ≤ floorGap (levels n) n from le_max_left _ _)
    have h2 := floor_pos (levels n) hn
    have ha : |1-levels n| ≤ max (levels n-1) 0 + floorGap (levels n) n := by
      rw [abs_le]
      constructor <;> linarith [le_max_left (levels n-1) 0,le_max_right (levels n-1) 0]
    linarith only [he,ha]
  by_cases hx : 0 ≤ e+|1-levels n|
  · have hy := mul_le_mul (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) hj) hu hx (by positivity)
    rw [mul_add] at hy
    change (4:ℝ)^last (levels n) n * exp (-2*clock (levels n) n) ≤ 1/2 at ht
    linarith only [hs,ht,hy]
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge hx)).trans zero_le_one

theorem score_range_event (m : ℕ) (hl : Critical levels c₀) (hc : 0 < c₀) (hc' : c₀ ≤ 1)
    (hb : 1 ≤ b) (hE : 0 ≤ E) (hC : 0 < C) :
    ∀ᶠ n in atTop, ∀ e ≤ E*Path.scale n, ∀ κ : ℕ → ℝ,
      (∀ j ∈ Icc 1 (last (levels n) n), |κ j| ≤ C*clock (levels n) n) →
      ScoreRange n m (last (levels n) n) b (levels n) e κ := by
  let K := b^2 + m + E + 1
  have hk₁ : b^2 ≤ K := by unfold K; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hk₂ : (m:ℝ) ≤ K := by unfold K; nlinarith
  have hk₃ : E+1 ≤ K := by unfold K; nlinarith [Nat.cast_nonneg (α := ℝ) m]
  filter_upwards [eventually_gt_atTop 0,positive_excess hl hc hc',
    score_ready hb hk₁ hk₂ (by positivity : 0 < m+C),
    hl.1.eventually_le_const (by norm_num : (1:ℝ) < 2),
    log_inf.eventually (eventually_ge_atTop 1),(clock_inf hl.1).eventually
      (eventually_ge_atTop 1),drift_all hl.1 K] with n hn hu hs h2 h1 ht hd
  intro e he κ hκ
  have ha := excess_budget h1 he hE hk₃ hu
  refine ⟨Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩, last_search hn ht,
    hd e ha,K,m+C,hs,?_,fun i hi => score_size hn ht (mem_Icc.mp hi).2 hC.le (hκ i hi)⟩
  simpa only [Path.scale,neg_div] using ha


end GraphClustering.Replicate
end
