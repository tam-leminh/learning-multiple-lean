module

public import EarlyThreshold

/-! Shell and final-ball estimates after multiplication by the observable event probability. -/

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


def rate (m : ℕ) (T z η : ℝ) := exp ((z-2*η + η/2)*sigma m T)

theorem rate_one (m : ℕ) (T : ℝ) (hη : 0 < η) (hz : 3*η ≤ z) :
    1 ≤ rate m T z η :=
  Real.one_le_exp_iff.mpr (mul_nonneg (by linarith) (sqrt_nonneg _))

theorem term_le (hm : m = 2*d) (hη : 0 < η) (hz : 3*η ≤ z)
    (hK : K * sigma m T ≤ T^(3/4:ℝ)) (α : ℝ) (j : ℕ) :
    term m d j (cutoff m α T z η K j) (exp (-α*T)) ≤ rate m T z η := by
  have h : (m:ℝ) = 2*d := by exact_mod_cast hm
  rw [Interval.term,show (m:ℝ)/2 - d = 0 by linarith,zero_mul,zero_add,cutoff]
  split
  · rw [exp_zero,one_mul]
    exact (min_le_left _ _).trans (rate_one m T hη hz)
  next h0 =>
    split
    next hj =>
      refine le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (exp_pos _).le)
        (le_trans ?_ (rate_one m T hη hz))
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_one_iff]
      linarith [lower_before (Nat.one_le_iff_ne_zero.mpr h0) hj]
    next =>
      refine le_trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (exp_pos _).le) ?_
      rw [mul_one]
      exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (half_pos hη).le) (sqrt_nonneg _))

theorem lastTerm_le (hm : m = 2*d) (hT : 0 < T) (hs : lowerSplit α T < boundaryHorizon T)
    (h : m * log (1+T) + m * (T^(1/4:ℝ) + log 2) + m/2 ≤ (η/2) * sigma m T)
    (z K : ℝ) : lastTerm m d (boundaryHorizon T) T
      (cutoff m α T z η K (boundaryHorizon T)) 0 ≤ rate m T z η := by
  have he : (m:ℝ) = 2*d := by exact_mod_cast hm
  have hh : m * s (boundaryHorizon T) - m ≤ cycleTime m (boundaryHorizon T) :=
    (cycleTime_bounds _ _).1
  rw [lastTerm,exp_zero,mul_one,cutoff,ite_eq_right (by omega),ite_eq_right (not_le.mpr hs),
    show (1+T)^m = exp (m * log (1+T)) by rw [exp_natCast_mul,exp_log (by positivity)],
    ← Real.exp_add,rate,exp_le_exp]
  have h0 := mul_le_mul_of_nonneg_left (endpoint T) (Nat.cast_nonneg (α := ℝ) m)
  linarith only [h0,hh,h,congrArg (fun x : ℝ => x * s (boundaryHorizon T)) he]

theorem size_le (hT : 1 ≤ T) (hJ : 1 ≤ boundaryHorizon T)
    (h : 1/log 2 ≤ T) : (boundaryHorizon T:ℝ) + 2 ≤ (1+T)^2 := by
  have hpos := Nat.floor_pos.mp (show 0 < boundaryHorizon T from hJ)
  have h₀ : (0:ℝ) < log 2 := log_pos (by norm_num)
  have h₁ : (boundaryHorizon T : ℝ) ≤ T^2 := calc
    _ ≤ (T-T^(1/4:ℝ))/log 2 := Nat.floor_le (zero_le_one.trans hpos)
    _ ≤ T/log 2 := div_le_div_of_nonneg_right (by have := zero_le_one.trans hT
                                                  exact sub_le_self _ (by positivity)) h₀.le
    _ = T * (1/log 2) := by ring
    _ ≤ T^2 := by rw [sq]; exact mul_le_mul_of_nonneg_left h (zero_le_one.trans hT)
  nlinarith

theorem bound_le (hm : m = 2*d) (hη : 0 < η) (hz : 3*η ≤ z)
    (hn : 1 ≤ n) (hT : 1 ≤ T) (hT' : 1/log 2 ≤ T)
    (hK : K * sigma m T ≤ T^(3/4:ℝ)) (hs : lowerSplit α T < boundaryHorizon T)
    (h : m * log (1+T) + m * (T^(1/4:ℝ) + log 2) + m/2 ≤ (η/2) * sigma m T) :
    Interval.bound m d n (boundaryHorizon T) T (exp (-α*T)) 0 (cutoff m α T z η K) ≤
      (1+T)^2 * rate m T z η := by
  have h₀ : ((n:ℝ)^2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀
    (one_le_pow₀ (by exact_mod_cast hn))
  have hu := term_le hm hη hz hK α
  have hl := lastTerm_le hm (zero_lt_one.trans_le hT) hs h z K
  have hr := rate_one m T hη hz
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (size_le hT (by omega) hT')
    (zero_le_one.trans hr))
  have hu' := sum_le_sum (s := range (boundaryHorizon T)) (fun j _ => hu j)
  rw [sum_const,card_range,nsmul_eq_mul] at hu'
  unfold Interval.bound
  linarith

theorem expense_le (hm : m = 2*d) (hη : 0 < η) (hz : 3*η ≤ z)
    (hn : 1 ≤ n) (hT : 1 ≤ clock l n) (hT' : 1/log 2 ≤ clock l n)
    (hK : K * sigma m (clock l n) ≤ (clock l n)^(3/4:ℝ))
    (hs : lowerSplit α (clock l n) < last l n) (hl : l ≤ 1)
    (h : m * log (1+clock l n) + m * ((clock l n)^(1/4:ℝ) + log 2) + m/2 ≤
      (η/2) * sigma m (clock l n))
    (t : Probe.Design b (probeTolerance r)) (V A C c₀ D : ℝ) :
    budget t m n d V A C l c₀ α z η K D ≤
      4 * ENNReal.ofReal (Interval.constant t m V A C) * ENNReal.ofReal D *
        ENNReal.ofReal (exp (3*log (1+clock l n) + (-η/2)*sigma m (clock l n))) := by
  have hpos := zero_lt_one.trans_le hT
  have h0 : surcharge m n b A c₀ l = 0 := by
    simp [surcharge,excess,not_lt.mpr hl]
  let T := clock l n
  let κ := cutoff m α T z η K
  have hu : 0 ≤ Interval.bound m d n (last l n) T (exp (-α*T)) 0 κ := by
    unfold Interval.bound
    refine add_nonneg (add_nonneg (sum_nonneg fun j _ =>
      (term_pos _ _ _ _ (exp_pos _)).le) (last_pos m d _ hpos.le _ _).le) (by positivity)
  have he : exp (3*log (1+T) + (-η/2)*sigma m T) =
      ((1+T)^2 * rate m T z η) * ((1+T) * exp (-(z-η) * sigma m T)) := by
    rw [show 3*log (1+T) + (-η/2)*sigma m T = 3 * log (1+T) +
      ((z-2*η+η/2) * sigma m T + -(z-η) * sigma m T) by ring,
      exp_add,exp_add,show exp (3*log (1+T)) = (1+T)^3 by
        simpa using (exp_natCast_mul 3 (log (1+T))).trans
          (congrArg (fun y : ℝ => y^3) (exp_log (show 0 < 1+T by unfold T; positivity)))]
    unfold rate
    ring
  dsimp only [κ,T] at hu
  simp only [budget,upper,h0,ENNReal.ofReal_mul' hu,rareCost]
  rw [mul_assoc D, ENNReal.ofReal_mul' (mul_nonneg
    (by positivity : 0 ≤ 1+clock l n) (exp_pos _).le),he,ENNReal.ofReal_mul'
      (mul_nonneg (show 0 ≤ 1+T by unfold T; positivity) (exp_pos _).le)]
  have hv := ENNReal.ofReal_le_ofReal (bound_le hm hη hz hn hT hT' hK hs h)
  refine le_trans (mul_le_mul_left (mul_le_mul_right (mul_le_mul_right hv _) _) _) ?_
  exact le_of_eq (by unfold T; ac_rfl)

theorem budget_zero (hm : m = 2*d) (hm' : 0 < m) (hl : Tendsto levels atTop (𝓝 1))
    (hl' : ∀ᶠ n in atTop, levels n ≤ 1) (hα : 0 < α) (hα' : α < 1)
    (hη : 0 < η) (hz : 3*η ≤ z)
    (t : Probe.Design b (probeTolerance r)) (V A C c₀ K D : ℝ) :
    Tendsto (fun n => budget t m n d V A C (levels n) c₀ α z η K D) atTop (𝓝 0) := by
  let T := fun n => clock (levels n) n
  have ht : Tendsto T atTop atTop := clock_inf hl
  have hu : Tendsto (fun n => exp (3*log (1+T n) + (-η/2)*sigma m (T n))) atTop (𝓝 0) := by
    have h := ((log_small ht hm').const_mul 3).add_const (-η/2)
    have hs := h.neg_mul_atTop (by linarith) (norm_inf ht hm')
    refine (Real.tendsto_exp_atBot.comp hs).congr' ?_
    filter_upwards [ht.eventually (eventually_gt_atTop 0)] with n hn
    have h0 : √(m * T n) ≠ 0 := (sigma_pos hm' hn).ne'
    simp only [Function.comp_apply,sigma]
    congr 1
    field_simp
  have hv := ENNReal.Tendsto.const_mul
    (a := 4 * ENNReal.ofReal (Interval.constant t m V A C) * ENNReal.ofReal D)
    (ENNReal.tendsto_ofReal hu) (Or.inr (by finiteness))
  rw [ENNReal.ofReal_zero,mul_zero] at hv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hv
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [eventually_ge_atTop 1,ht.eventually (eventually_ge_atTop 1),
    ht.eventually (eventually_ge_atTop (1/log 2)),sigma_small m K ht,
    lower_split_range ht hα hα',hl',last_slack hm' hη ht] with n hn hx hy hK hs h₁ h₂
  exact expense_le hm hη hz hn hx hy hK.1 hs.2 h₁ h₂ t V A C c₀ D

end GraphClustering.Early
end
