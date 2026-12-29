module

public import RiskShellClock

/-! A single coefficient of order inverse time for all shells, including the outer region. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Replicate GraphClustering.Interval GraphClustering.Cycle
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.BoundaryRisk

variable {m n p j J d : ℕ}
variable {b a T A C c B R F H K V W D Δ ε η ξ r L u : ℝ}
variable {Z : ℝ}


theorem early_tail (ha : 0 ≤ a) (ht : TimeReady m a T) (hj : (j:ℝ) ≤ T^(1/8:ℝ)) :
    exp (cycleTime m j) * exp (-T^(1/4:ℝ)/4) ≤
      shellFactor m j (Paired.cutoff 0 a j) / T := by
  have hT := zero_lt_one.trans_le ht.1
  rw [le_div_iff₀ hT]
  conv_lhs => rhs; rw [← Real.exp_log hT]
  rw [← exp_add,← exp_add,shellFactor,Paired.cutoff,exp_le_exp]
  linarith only [early_time ha ht hj]

theorem early_power (ha : 0 ≤ a) (ht : TimeReady m a T) (hj : (j:ℝ) ≤ T^(1/8:ℝ))
    (hK : 0 < K) (b : ℝ) :
    exp (cycleTime m j) * Paired.price m j K T b (2*a) ≤
      K * (exp b + 1) / T * shellFactor m j (Paired.cutoff 0 a j) := by
  have hT := zero_lt_one.trans_le ht.1
  have he : exp (cycleTime m j) *
      exp (Paired.cutoff b (2*a) j - cycleTime m j/2) ≤
      exp b * shellFactor m j (Paired.cutoff 0 a j) := by
    rw [← exp_add,shellFactor,← exp_add,exp_le_exp,Paired.cutoff,Paired.cutoff]
    linarith only [mul_nonneg ha (by positivity : 0 ≤ (j:ℝ)^(1/4:ℝ))]
  have he' := mul_le_mul_of_nonneg_left he (div_pos hK hT).le
  have ht' := mul_le_mul_of_nonneg_left (early_tail ha ht hj) hK.le
  unfold Paired.price
  exact le_trans (le_of_eq (by ring)) ((add_le_add he' ht').trans_eq (by ring))

def earlyFactor (m : ℕ) (Z K b : ℝ) :=
  ((2*Z)^m * exp m) * (K * (exp b + 1))

theorem early_price (hZ : 0 < Z) (hK : 0 < K) (ha : 0 ≤ a)
    (ht : TimeReady m a T) (hj : (j:ℝ) ≤ T^(1/8:ℝ)) (b : ℝ) :
    scalePrice m j Z K T b (2*a) ≤ ENNReal.ofReal (earlyFactor m Z K b / T *
      shellFactor m j (Paired.cutoff 0 a j)) := by
  have hT := zero_lt_one.trans_le ht.1
  have hv : 0 ≤ Paired.price m j K T b (2*a) := by unfold Paired.price; positivity
  have hg : Z / spacing (j+1) = (2*Z)*2^j := by
    rw [spacing,div_inv_eq_mul,pow_succ]
    ring
  rw [scalePrice,hg,← ENNReal.ofReal_mul (by positivity),mul_pow]
  refine ENNReal.ofReal_le_ofReal ?_
  calc
    _ ≤ ((2*Z)^m * (exp m * exp (cycleTime m j))) * Paired.price m j K T b (2*a) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (dyadic_growth m j) (by positivity)) hv
    _ = ((2*Z)^m * exp m) * (exp (cycleTime m j) * Paired.price m j K T b (2*a)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (early_power ha ht hj hK b)
      (by positivity : 0 ≤ (2*Z)^m * exp m)).trans_eq (by unfold earlyFactor; ring)

theorem late_price (hD : 0 < D) (ha : 32 ≤ a) (ht : 1 ≤ T)
    (hj : T^(1/8:ℝ) ≤ (j:ℝ)) (m : ℕ) (b : ℝ) :
    D * shellFactor m j (Paired.cutoff b (2*a) j) ≤
      D * exp b / T * shellFactor m j (Paired.cutoff 0 a j) := by
  have hT := zero_lt_one.trans_le ht
  rw [div_mul_eq_mul_div,le_div_iff₀ hT,mul_assoc D,mul_assoc D]
  refine mul_le_mul_of_nonneg_left ?_ hD.le
  conv_lhs => rhs; rw [← Real.exp_log hT]
  rw [shellFactor,shellFactor,← exp_add,← exp_add,exp_le_exp,Paired.cutoff,Paired.cutoff]
  linarith only [later_time ha ht hj]

theorem last_price (ht : 1 ≤ T) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (m n J : ℕ) :
    fineFactor m n J T (Paired.cutoff b (2*a) J) 0 ≤
      exp b * fineFactor m n J T (Paired.cutoff 0 a J) 0 := by
  have hT := zero_lt_one.trans_le ht
  rw [fineFactor,fineFactor,mul_add,mul_left_comm (exp b)]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity))
    (le_mul_of_one_le_left (by positivity) (Real.one_le_exp_iff.mpr hb))
  rw [core,core,← Real.exp_add,exp_le_exp,Paired.cutoff,Paired.cutoff]
  linarith only [mul_nonneg ha (by positivity : 0 ≤ (J:ℝ)^(1/4:ℝ))]

def combined (m : ℕ) (Z K b D : ℝ) := max (earlyFactor m Z K b) (D * exp b)

theorem refined {x : ℝ≥0∞} (hZ : 0 < Z) (hK : 0 < K) (hD : 0 < D) (hR : 0 < R)
    (hb : 0 ≤ b) (ha : 32 ≤ a) (hJ : 1 ≤ J) (ht : TimeReady m a T)
    (hs : Separated x m J Δ Z K T b (2*a))
    (he : Estimates x m n J Δ T (Paired.cutoff b (2*a)) D R 0) :
    Estimates x m n J Δ T (Paired.cutoff 0 a) (combined m Z K b D / T) (R * exp b) 0 := by
  have hT := zero_lt_one.trans_le ht.1
  have ha' : 0 ≤ a := by linarith
  have h₀ (j : ℕ) (hj : j < J) (hj' : (j:ℝ) ≤ T^(1/8:ℝ)) (hd : spacing (j+1) < Δ)
      (hu : 1 ≤ j → Δ ≤ spacing j) :
      x ≤ ENNReal.ofReal (combined m Z K b D / T * shellFactor m j (Paired.cutoff 0 a j)) := by
    refine (hs j hj hj' hd hu).trans ((early_price hZ hK ha' ht hj' b).trans ?_)
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (le_max_left _ _) hT.le) (exp_pos _).le)
  constructor
  · intro hd
    have hh := h₀ 0 hJ (by simp; positivity) (spacing_one.trans_lt hd) (by simp)
    simpa [shellFactor,Paired.cutoff,cycleTime,Real.zero_rpow (by norm_num : (1:ℝ)/4 ≠ 0)] using hh
  · intro j hj hj' hd hu
    rcases le_total (j:ℝ) (T^(1/8:ℝ)) with hi|hi
    · exact h₀ j hj' hi hd (fun _ => hu)
    refine (he.shell j hj hj' hd hu).trans (ENNReal.ofReal_le_ofReal
      ((late_price hD ha ht.1 hi m b).trans ?_))
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_max_right _ _) hT.le)
      (exp_pos _).le
  · intro hd
    refine (he.fine hd).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (last_price ht.1 ha' hb m n J) hR.le

end GraphClustering.BoundaryRisk
end
