module

public import BrownianPrefixes

/-! The two split indices and normalized Gaussian grid in Appendices I and J. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.GaussianPath
open scoped Topology NNReal ENNReal Classical
namespace GraphClustering.SearchLimit

variable {m : ℕ} {T : ℕ → ℝ} {x α C : ℝ} {s t : ℝ≥0} {a b : ℕ → ℕ}


def upperSplit (α C T : ℝ) := ⌈(α * T + C) / log 2⌉₊

def lowerSplit (α T : ℝ) := ⌊(α * T - T ^ (3 / 4 : ℝ)) / log 2⌋₊

def scaled (m : ℕ) (T : ℝ) (j : ℕ) : ℝ≥0 :=
  time m j / (m * T).toNNReal

def AtScale (T : ℕ → ℝ) (a : ℕ → ℕ) (x : ℝ) : Prop :=
  Tendsto (fun n => (a n : ℝ) * log 2 / T n) atTop (𝓝 x)

theorem floor_scale (hT : Tendsto T atTop atTop) {U : ℕ → ℝ}
    (hU : ∀ᶠ n in atTop, 0 ≤ U n) (hl : Tendsto (fun n => U n / T n) atTop (𝓝 x)) :
    AtScale T (fun n => ⌊U n / log 2⌋₊) x := by
  have hlog : 0 < log 2 := log_pos (by norm_num)
  have h := hl.sub ((tendsto_const_nhds (x := log 2)).div_atTop hT)
  rw [sub_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h hl ?_ ?_
  · filter_upwards [hT.eventually (eventually_ge_atTop 0)] with n hn
    rw [← sub_div]
    refine div_le_div_of_nonneg_right ?_ hn
    have := (div_lt_iff₀ hlog).mp (Nat.lt_floor_add_one (U n / log 2))
    linarith
  · filter_upwards [hU, hT.eventually (eventually_ge_atTop 0)] with n hu hn
    exact div_le_div_of_nonneg_right
      ((le_div_iff₀ hlog).mp (Nat.floor_le (div_nonneg hu hlog.le))) hn

theorem upper_scale (hT : Tendsto T atTop atTop) (hα : 0 < α) (C : ℝ) :
    AtScale T (fun n => upperSplit α C (T n)) α := by
  have hlog : 0 < log 2 := log_pos (by norm_num)
  have h (c : ℝ) : Tendsto (fun n => (α * T n + c) / T n) atTop (𝓝 α) := by
    have h' := (tendsto_const_nhds (x := α)).add ((tendsto_const_nhds (x := c)).div_atTop hT)
    rw [add_zero] at h'
    refine h'.congr' ?_
    filter_upwards [hT.eventually (eventually_gt_atTop 0)] with n hn
    rw [add_div, mul_div_cancel_right₀ _ hn.ne']
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (h C) (h (C + log 2)) ?_ ?_
  · filter_upwards [hT.eventually (eventually_ge_atTop 0)] with n hn
    exact div_le_div_of_nonneg_right ((div_le_iff₀ hlog).mp (Nat.le_ceil _)) hn
  · filter_upwards [hT.eventually (eventually_gt_atTop 0), (h C).eventually_const_lt hα]
      with n hn hp
    refine div_le_div_of_nonneg_right ?_ hn.le
    rw [lt_div_iff₀ hn, zero_mul] at hp
    have hu := div_nonneg hp.le hlog.le
    have := (lt_div_iff₀ hlog).mp (show (⌈(α * T n + C) / log 2⌉₊ : ℝ) - 1 <
      (α * T n + C) / log 2 by linarith [Nat.ceil_lt_add_one hu])
    unfold upperSplit
    linarith

theorem lower_scale (hT : Tendsto T atTop atTop) (hα : 0 < α) :
    AtScale T (fun n => lowerSplit α (T n)) α := by
  have h : Tendsto (fun n => T n ^ (3 / 4 : ℝ) / T n) atTop (𝓝 0) := by
    refine ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hT).congr' ?_
    filter_upwards [hT.eventually (eventually_gt_atTop 0)] with n hn
    simp only [Function.comp_apply, ← rpow_sub_one hn.ne']
    norm_num
  have h' := (tendsto_const_nhds (x := α)).sub h
  rw [sub_zero] at h'
  refine floor_scale hT ?_ (h'.congr' ?_)
  · filter_upwards [hT.eventually (eventually_gt_atTop 0), h.eventually_lt_const hα] with n hn hl
    exact sub_nonneg.mpr ((div_lt_iff₀ hn).mp hl).le
  · filter_upwards [hT.eventually (eventually_gt_atTop 0)] with n hn
    rw [sub_div, mul_div_cancel_right₀ _ hn.ne']

theorem start_scale (T : ℕ → ℝ) : AtScale T (fun _ => 0) 0 := by
  simp [AtScale]

theorem last_scale (hT : Tendsto T atTop atTop) :
    AtScale T (fun n => boundaryHorizon (T n)) 1 :=
  boundaryHorizon_scale_tendsto hT

theorem AtScale.succ (ha : AtScale T a x) (hT : Tendsto T atTop atTop) :
    AtScale T (fun n => a n + 1) x := by
  unfold AtScale at *
  have h := ha.add ((tendsto_const_nhds (x := log 2)).div_atTop hT)
  simpa only [add_zero, ← add_div, Nat.cast_add_one, add_mul, one_mul] using h

theorem AtScale.lt (ha : AtScale T a x) (hb : AtScale T b α) (hT : Tendsto T atTop atTop)
    (h : x < α) : ∀ᶠ n in atTop, a n < b n := by
  unfold AtScale at *
  filter_upwards [hT.eventually (eventually_gt_atTop 0), ha.eventually_lt hb h] with n hn hl
  have := lt_of_mul_lt_mul_right ((div_lt_div_iff_of_pos_right hn).mp hl)
    (log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
  exact_mod_cast this

theorem AtScale.scaled_limit (ha : AtScale T a s) (hT : Tendsto T atTop atTop) (hm : 0 < m) :
    Tendsto (fun n => scaled m (T n) (a n)) atTop (𝓝 s) := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  unfold AtScale at ha
  have hl := ha.sub ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hT)
  rw [sub_zero] at hl
  apply NNReal.tendsto_coe.mp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl ha ?_ ?_
  · filter_upwards [hT.eventually (eventually_gt_atTop 0)] with n hn
    rw [scaled, NNReal.coe_div, Real.coe_toNNReal _ (by positivity), ← sub_div,
      ← div_div (↑(time m (a n)) : ℝ)]
    apply div_le_div_of_nonneg_right _ hn.le
    rw [le_div_iff₀ hm']
    change _ ≤ cycleTime m (a n)
    linarith only [(cycleTime_bounds m (a n)).1]
  · filter_upwards [hT.eventually (eventually_gt_atTop 0)] with n hn
    rw [scaled, NNReal.coe_div, Real.coe_toNNReal _ (by positivity), ← div_div (↑(time m (a n)) : ℝ)]
    apply div_le_div_of_nonneg_right _ hn.le
    rw [div_le_iff₀ hm', mul_comm _ (m : ℝ)]
    exact (cycleTime_bounds m (a n)).2

theorem scaled_mono (m : ℕ) (T : ℝ) : Monotone (scaled m T) :=
  fun _ _ h => div_le_div_of_nonneg_right (time_mono m h) (by positivity)

theorem approximate (hT : Tendsto T atTop atTop) (hm : 0 < m)
    (ha : AtScale T a s) (hb : AtScale T b t) (hst : s < t) {u : ℝ≥0} (hu : u ∈ Set.Icc s t) :
    ∃ j : ℕ → ℕ, (∀ᶠ n in atTop, j n ∈ Finset.Icc (a n) (b n)) ∧
      Tendsto (fun n => scaled m (T n) (j n)) atTop (𝓝 u) := by
  let k n := ⌊((u : ℝ) * T n) / log 2⌋₊
  have hk : AtScale T k u := by
    refine floor_scale hT ?_ (tendsto_const_nhds.congr' ?_)
    · filter_upwards [hT.eventually (eventually_gt_atTop 0)] with n hn
      exact mul_nonneg u.coe_nonneg hn.le
    · filter_upwards [hT.eventually (eventually_gt_atTop 0)] with n hn
      rw [mul_div_cancel_right₀ _ hn.ne']
  refine ⟨fun n => max (a n) (min (k n) (b n)), ?_, ?_⟩
  · filter_upwards [ha.lt hb hT (NNReal.coe_lt_coe.mpr hst)] with n hn
    exact Finset.mem_Icc.mpr ⟨le_max_left _ _, max_le hn.le (min_le_right _ _)⟩
  · have hh := (ha.scaled_limit hT hm).max ((hk.scaled_limit hT hm).min (hb.scaled_limit hT hm))
    simp only [min_eq_left hu.2, max_eq_right hu.1] at hh
    simpa only [(scaled_mono m _).map_max, (scaled_mono m _).map_min] using hh

theorem upper_split_range (hT : Tendsto T atTop atTop) (hα : 0 < α) (hα' : α < 1) (C : ℝ) :
    ∀ᶠ n in atTop, 1 ≤ upperSplit α C (T n) ∧ upperSplit α C (T n) < boundaryHorizon (T n) :=
  ((start_scale T).lt (upper_scale hT hα C) hT hα).and
    ((upper_scale hT hα C).lt (last_scale hT) hT hα')

theorem lower_split_range (hT : Tendsto T atTop atTop) (hα : 0 < α) (hα' : α < 1) :
    ∀ᶠ n in atTop, 1 ≤ lowerSplit α (T n) ∧ lowerSplit α (T n) < boundaryHorizon (T n) :=
  ((start_scale T).lt (lower_scale hT hα) hT hα).and
    ((lower_scale hT hα).lt (last_scale hT) hT hα')

theorem norm_inf (hT : Tendsto T atTop atTop) (hm : 0 < m) :
    Tendsto (fun n => √(m * T n)) atTop atTop :=
  tendsto_sqrt_atTop.comp (hT.const_mul_atTop (by exact_mod_cast hm : 0 < (m : ℝ)))

theorem log_small (hT : Tendsto T atTop atTop) (hm : 0 < m) :
    Tendsto (fun n => log (1 + T n) / √(m * T n)) atTop (𝓝 0) := by
  have hl := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero.comp hT
  simp only [← sqrt_eq_rpow] at hl
  have hh := ((tendsto_const_nhds (x := log 2)).div_atTop (tendsto_sqrt_atTop.comp hT)).add hl
  simp only [Function.comp_apply, add_zero, ← add_div] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh ?_ ?_
  · filter_upwards [hT.eventually (eventually_ge_atTop 0)] with n hn
    exact div_nonneg (log_nonneg (le_add_of_nonneg_right hn)) (sqrt_nonneg _)
  · filter_upwards [hT.eventually (eventually_ge_atTop 1)] with n hn
    have ht : 0 < T n := zero_lt_one.trans_le hn
    rw [← log_mul (by norm_num : (2 : ℝ) ≠ 0) ht.ne']
    exact div_le_div₀ (log_nonneg (by linarith)) (log_le_log (by positivity) (by linarith))
      (sqrt_pos.2 ht) (sqrt_le_sqrt (le_mul_of_one_le_left ht.le (Nat.one_le_cast.mpr hm)))

end GraphClustering.SearchLimit
end
