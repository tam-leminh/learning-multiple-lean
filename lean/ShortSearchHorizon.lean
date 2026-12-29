module

public import ShortGaussianCoupling
public import ReplicateHorizon

/-! The shortened dyadic search. The number of coordinates, the largest
order and the coupling cost are controlled uniformly in the observation law. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory
open scoped Classical Topology ENNReal NNReal RealInnerProductSpace ProbabilityTheory
namespace GraphClustering.ShortSearch

open GraphClustering.Cycle Replicate ShortGaussian

variable {m d n l p : ℕ} {B C K : ℝ}

def divisor (d : ℕ) := 40 * ((d:ℝ)+2) * log 2

def stop (d n : ℕ) := ⌊log n / divisor d⌋₊

theorem divisor_large (d : ℕ) : 1 ≤ divisor d := by
  have h := le_log_one_add_of_nonneg (show (0:ℝ) ≤ 1 by norm_num)
  norm_num at h
  unfold divisor
  nlinarith [Nat.cast_nonneg (α := ℝ) d]

theorem divisor_pos (d : ℕ) : 0 < divisor d := zero_lt_one.trans_le (divisor_large _)

theorem stop_bound (d n : ℕ) : (stop d n:ℝ) * divisor d ≤ log n :=
  (le_div_iff₀ (divisor_pos d)).mp (Nat.floor_le (div_nonneg (log_natCast_nonneg _) (divisor_pos d).le))

theorem stop_le_log (d n : ℕ) : (stop d n:ℝ) ≤ log n :=
  (le_mul_of_one_le_right (Nat.cast_nonneg _) (divisor_large d)).trans (stop_bound d n)

theorem stop_scale (d n : ℕ) :
    (stop d n:ℝ) * log 2 * d ≤ log n/40 ∧ 2 * (stop d n:ℝ) * log 2 ≤ log n/40 := by
  have h := stop_bound d n
  unfold divisor at h
  have ht := mul_nonneg (Nat.cast_nonneg (α := ℝ) (stop d n))
    (log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  constructor <;> linarith only [h,ht,mul_nonneg ht (Nat.cast_nonneg (α := ℝ) d)]

theorem power_le (d n : ℕ) : ((4^stop d n:ℕ):ℝ) ≤ exp (log n/40) := by
  rw [Nat.cast_pow,Nat.cast_ofNat,show (4:ℝ) = 2^2 by norm_num,
    ← exp_log (by norm_num : (0:ℝ) < 2), ← exp_natCast_mul, ← exp_natCast_mul,
    Nat.cast_ofNat, exp_le_exp]
  linarith only [(stop_scale d n).2]

theorem stop_eventually (d : ℕ) :
    ∀ᶠ n in atTop, 1 ≤ clock 1 n ∧ 0 < stop d n ∧ stop d n ≤ last 1 n ∧
      clock 1 n ≤ divisor d * stop d n := by
  have hc : Tendsto (clock 1) atTop atTop := clock_inf (levels := fun _ => 1) tendsto_const_nhds
  filter_upwards [eventually_gt_atTop 0, hc.eventually (eventually_ge_atTop 1),
    hc.eventually (Coupling.small_half 1), log_inf.eventually (eventually_ge_atTop (divisor d))]
    with n hn ht hs hd
  have he := clock_fine hn (l := 1) (by linarith [scale_pos hn])
  have hl : 1 ≤ stop d n := Nat.le_floor (by simpa using (one_le_div (divisor_pos d)).mpr hd)
  refine ⟨ht,hl,?_,?_⟩
  · apply Nat.le_floor
    rw [le_div_iff₀ (log_pos (by norm_num))]
    simp only [Coupling.reserve,one_mul,Coupling.quarter] at hs
    linarith only [he,hs,(stop_scale d n).2,ht]
  have hu := (div_lt_iff₀ (divisor_pos d)).mp (Nat.lt_floor_add_one (log n / divisor d))
  change log n < ((stop d n:ℝ) + 1) * divisor d at hu
  have hk : 1 ≤ (stop d n:ℝ) := by exact_mod_cast hl
  linarith only [he,hu,mul_le_mul_of_nonneg_right hk (divisor_pos d).le,divisor_pos d]

theorem small_power (a C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C * (log n)^a ≤ exp (log n/100) := by
  have h := (log_scale a (1/100) (by norm_num)).const_mul C
  rw [mul_zero] at h
  filter_upwards [h.eventually_le_const zero_lt_one, eventually_gt_atTop 0] with n hn hp
  rw [← mul_assoc, rpow_def_of_pos (by positivity : 0 < (n:ℝ)),
    show log n * -(1/100) = -(log n/100) by ring, exp_neg, ← div_eq_mul_inv,
    div_le_one (exp_pos _)] at hn
  exact hn

theorem error_bound (d : ℕ) :
    ∀ᶠ n in atTop, cycleError (4^stop d n) n (log n) ≤ exp (-(3/2)*clock 1 n) := by
  filter_upwards [small_power 2 1, eventually_gt_atTop 0] with n hs hn
  rw [one_mul, Real.rpow_two] at hs
  rw [cycleError, clock_fine hn (by linarith [scale_pos hn]),
    rpow_def_of_pos (by positivity : 0 < (n:ℝ))]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right (power_le d n) (exp_pos _).le)
    hs (sq_nonneg _) (by positivity)).trans ?_
  rw [← exp_add, ← exp_add,exp_le_exp]
  linarith [log_natCast_nonneg n]

theorem error_limit (d : ℕ) :
    Tendsto (fun n => cycleError (4^stop d n) n (log n) * (log n)^5) atTop (𝓝 0) := by
  have h := log_scale 5 (1/4) (by norm_num)
  rw [show (5:ℝ) = ↑(5:ℕ) by norm_num] at h
  simp only [Real.rpow_natCast] at h
  apply squeeze_zero' _ _ h
  · exact Eventually.of_forall fun n => by unfold cycleError; positivity
  filter_upwards [error_bound d,eventually_gt_atTop 0] with n he hn
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [clock_fine hn (by linarith [scale_pos hn])] at he
  refine he.trans_eq ?_
  rw [rpow_def_of_pos (by positivity : 0 < (n:ℝ))]
  ring_nf

theorem count_le {I : Type} [Fintype I] (hB : 0 ≤ B)
    (v : I → ℕ) (hv : ∀ i, v i ∈ Icc 1 (stop d n))
    (hc : ∀ j ∈ Icc 1 (stop d n),
      ((univ.filter fun i => v i = j).card:ℝ) ≤ B*((2:ℝ)^j)^d) :
    (Fintype.card I:ℝ) ≤ log n * (B * exp (log n/40)) := by
  have h : (Fintype.card I:ℝ) = ∑ i : I, (1:ℝ) := by simp
  rw [h, ← sum_fiberwise_of_maps_to (s := univ) (fun i _ => hv i)]
  refine (sum_le_card_nsmul _ _ (B * exp (log n/40)) ?_).trans ?_
  · intro j hj
    rw [sum_const,nsmul_eq_mul,mul_one]
    refine (hc j hj).trans (mul_le_mul_of_nonneg_left ?_ hB)
    have he : ((2:ℝ)^j)^d = exp ((j:ℝ)*log 2*d) := by
      rw [mul_comm _ (d:ℝ),exp_natCast_mul,exp_natCast_mul,exp_log (by norm_num)]
    rw [he,exp_le_exp]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (mem_Icc.mp hj).2) (log_nonneg (by norm_num : (1:ℝ) ≤ 2)))
      (Nat.cast_nonneg _)).trans (stop_scale d n).1
  rw [nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
  exact mul_le_mul_of_nonneg_right (stop_le_log _ _) (by positivity)

theorem size_eventually (m d : ℕ) (hB : 0 ≤ B) :
    ∀ᶠ n in atTop, ∀ {I : Type} [Fintype I] (v : I → ℕ), (∀ i, v i ∈ Icc 1 (stop d n)) →
      (∀ j ∈ Icc 1 (stop d n), ((univ.filter fun i => v i = j).card:ℝ) ≤ B*((2:ℝ)^j)^d) →
      (Fintype.card (I × Fin m):ℝ) ≤ exp (clock 1 n / 4) := by
  filter_upwards [small_power 1 (B*m),eventually_gt_atTop 0] with n hs hn
  intro I _ v hv hc
  rw [Real.rpow_one] at hs
  rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
  refine (mul_le_mul_of_nonneg_right (count_le hB v hv hc) (Nat.cast_nonneg _)).trans ?_
  rw [show log n * (B * exp (log n/40)) * m = B*m*log n * exp (log n/40) by ring]
  refine (mul_le_mul_of_nonneg_right hs (exp_pos _).le).trans ?_
  rw [← exp_add, exp_le_exp, clock_fine hn (by linarith [scale_pos hn])]
  linarith [log_natCast_nonneg n]

theorem rate_eventually :
    ∀ᶠ n in atTop, Coupling.rate (clock 1 n) ≤ 1 / √(clock 1 n) := by
  filter_upwards [small_power 1 1,eventually_gt_atTop 0,stop_eventually 1] with n hs hn ht
  rw [one_mul,Real.rpow_one] at hs
  have hc := ht.1
  have he := clock_fine hn (l := 1) (by linarith [scale_pos hn])
  rw [Coupling.rate, neg_div, exp_neg, ← one_div]
  have hc' := zero_lt_one.trans_le hc
  refine one_div_le_one_div_of_le (sqrt_pos.mpr hc') ?_
  have hl : √(clock 1 n) ≤ clock 1 n := sqrt_le_iff.mpr ⟨hc'.le,by nlinarith⟩
  exact hl.trans ((show clock 1 n ≤ log n by linarith).trans
    (hs.trans (exp_le_exp.mpr (by linarith))))

end GraphClustering.ShortSearch
end
