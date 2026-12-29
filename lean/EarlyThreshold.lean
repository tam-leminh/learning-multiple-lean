module

public import SearchLimitLower
public import InferenceBound

/-! The split, deviations and two score cutoffs for one bin of the argument in Lemma 11. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Replicate GraphClustering.Interval GraphClustering.Few GraphClustering.Inference GraphClustering.SearchLimit
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Early

variable {Θ G X : Type} [MeasurableSpace Θ] [MeasurableSpace G] [MeasurableSpace X]
variable {m n d j k p : ℕ} {l T b r A α V W C c₀ ε ξ a η z K : ℝ} {levels : ℕ → ℝ}
variable {P : Θ → Experiment G X n p} {E : Experiment G X n p} {q : Measure G}
variable {μ : Measure Θ} {c : Θ → ℝ} {gap : Θ → Θ → ℝ}
variable {t : Probe.Design b (probeTolerance r)} {κ : ℕ → ℝ}


def sigma (m : ℕ) (T : ℝ) := √(m*T)

def cutoff (m : ℕ) (α T z η K : ℝ) (j : ℕ) :=
  if j = 0 then 0 else if j ≤ lowerSplit α T then K * sigma m T else (z-2*η) * sigma m T

def rareCost (m : ℕ) (T C v : ℝ) := C * (1+T) * exp (-v * sigma m T)

def budget (t : Probe.Design b (probeTolerance r)) (m n d : ℕ) (V A C l c₀ α z η K D : ℝ) :=
  let T := clock l n
  let e := exp (-α*T)
  let κ := cutoff m α T z η K
  4 * ENNReal.ofReal (upper t m n d V A C l c₀ e κ) *
    ENNReal.ofReal (rareCost m T D (z-η))

theorem cutoff_zero (m : ℕ) (α T z η K : ℝ) : cutoff m α T z η K 0 = 0 := by
  simp [cutoff]

theorem sigma_pos (hm : 0 < m) (hT : 0 < T) : 0 < sigma m T := by
  unfold sigma
  positivity

theorem sigma_low {T : ℕ → ℝ} (ht : Tendsto T atTop atTop) (m : ℕ) :
    Tendsto (fun n => (T n)^(1/4:ℝ) / sigma m (T n)) atTop (𝓝 0) := by
  have h := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/4)).comp ht).div_const √m
  rw [zero_div] at h
  refine h.congr' ?_
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with n hn
  simp only [Function.comp_apply,sigma,Real.sqrt_mul (Nat.cast_nonneg m),
    Real.sqrt_eq_rpow (T n),show -(1/4:ℝ) = 1/4-1/2 by norm_num,Real.rpow_sub hn]
  ring

theorem sigma_high (m : ℕ) {T : ℕ → ℝ} (ht : Tendsto T atTop atTop) :
    Tendsto (fun n => sigma m (T n) / (T n)^(3/4:ℝ)) atTop (𝓝 0) := by
  have h := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/4)).comp ht).const_mul √m
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with n hn
  simp only [Function.comp_apply,sigma,Real.sqrt_mul (Nat.cast_nonneg m),
    Real.sqrt_eq_rpow (T n),show -(1/4:ℝ) = 1/2-3/4 by norm_num,Real.rpow_sub hn]
  ring

theorem sigma_small (m : ℕ) (K : ℝ) {T : ℕ → ℝ} (ht : Tendsto T atTop atTop) :
    ∀ᶠ n in atTop, K * sigma m (T n) ≤ (T n)^(3/4:ℝ) ∧ (T n)^(3/4:ℝ) ≤ T n := by
  have h := (sigma_high m ht).const_mul K
  rw [mul_zero] at h
  filter_upwards [ht.eventually (eventually_ge_atTop 1),h.eventually_le_const zero_lt_one]
    with n hn hu
  have ht' := zero_lt_one.trans_le hn
  rw [← mul_div_assoc,div_le_iff₀ (by positivity),one_mul] at hu
  exact ⟨hu,Real.rpow_le_self_of_one_le hn (by norm_num)⟩

theorem cutoff_size (m : ℕ) (hl : Tendsto levels atTop (𝓝 1)) (α z η K : ℝ) :
    ∀ᶠ n in atTop, Cutoffs (levels n) n 1 (cutoff m α (clock (levels n) n) z η K) := by
  have ht := clock_inf hl
  filter_upwards [sigma_small m |K| ht,sigma_small m |z-2*η| ht] with n hk hz j hj
  have h0 := (mem_Icc.mp hj).1
  rw [cutoff,ite_eq_right (show j ≠ 0 by omega),one_mul]
  have ha : 0 ≤ sigma m (clock (levels n) n) := sqrt_nonneg _
  split <;> rw [abs_mul,abs_of_nonneg ha]
  · exact hk.1.trans hk.2
  · exact hz.1.trans hz.2

theorem last_slack (hm : 0 < m) (hη : 0 < η) {T : ℕ → ℝ} (ht : Tendsto T atTop atTop) :
    ∀ᶠ n in atTop, m * log (1+T n) + m * ((T n)^(1/4:ℝ) + log 2) + m/2 ≤
      (η/2) * sigma m (T n) := by
  have h₁ := (log_small ht hm).const_mul (m:ℝ)
  have h₂ := ((sigma_low ht m).add ((norm_inf ht hm).const_div_atTop (log 2))).const_mul (m:ℝ)
  have h := (h₁.add h₂).add ((norm_inf ht hm).const_div_atTop (m/2:ℝ))
  simp only [mul_zero,zero_add] at h
  filter_upwards [h.eventually_le_const (half_pos hη),ht.eventually (eventually_gt_atTop 0)]
    with n hn hp
  rw [sigma,← mul_div_assoc,← add_div,← mul_div_assoc,← add_div,← add_div] at hn
  exact (div_le_iff₀ (sigma_pos hm hp)).mp hn

theorem lower_before (hj : 1 ≤ j) (hh : j ≤ lowerSplit α T) :
    s j ≤ α*T-T^(3/4:ℝ) := by
  have hpos := Nat.floor_pos.mp (show 0 < lowerSplit α T by omega)
  exact (le_div_iff₀ (log_pos (by norm_num : (1:ℝ) < 2))).mp
    ((Nat.cast_le.mpr hh).trans (Nat.floor_le (zero_le_one.trans hpos)))

theorem endpoint (T : ℝ) :
    T - T^(1/4:ℝ) ≤ s (boundaryHorizon T) + log 2 := by
  have h := (div_lt_iff₀ (log_pos (by norm_num : (1:ℝ) < 2))).mp
    (Nat.lt_floor_add_one ((T-T^(1/4:ℝ))/log 2))
  rw [add_mul,one_mul] at h
  exact h.le

end GraphClustering.Early
end
