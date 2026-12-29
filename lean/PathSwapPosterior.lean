module

public import PathSwapAverage
public import PathSwapHoeffding
public import DegreeAverages

/-!
Appendix N, Step 1. Condition on the graph and signs for the auxiliary
draw concentration. The resulting conditional mean is a degree statistic
to which (34) applies. Dividing all rates by the common upper bound R
keeps every summand in the interval [-1,1].
-/

@[expose] public section
noncomputable section
namespace GraphClustering.Path
open Degree Finset

variable {ℓ n : ℕ} {δ R τ t : ℝ} {η : Param ℓ}

def posteriorRate (η : Param ℓ) (R : ℝ) (k : ℕ) : ℝ :=
  ∑ i, posterior η k i * (η.2 i / R)

def auxiliaryRate (η : Param ℓ) (R : ℝ) (s : Bool)
    (x : Fin n → Label ℓ) (h : Fin n → Fin ℓ) : ℝ :=
  (∑ i, (if s then (if (x i).2 then 1 else -1) else 1) * (η.2 (h i) / R)) / n

def rateTarget (η : Param ℓ) (R : ℝ) (s : Bool) : ℝ :=
  if s then 0 else mean η / R

variable [NeZero ℓ]

theorem posteriorRate_bound (hδ : 0 < δ) (hη : InBox δ R η) (k : ℕ) :
    |posteriorRate η R k| ≤ 1 := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum ?_).trans_eq (posterior_sum hδ hη k)
  intro i _
  have hy := hδ.trans_le (hη.rate i)
  have hr := hy.trans_le (hη.rate_le i)
  have hw := (posterior_pos hδ hη k i).le
  rw [abs_mul, abs_of_nonneg hw, abs_of_nonneg (div_nonneg hy.le hr.le)]
  exact mul_le_of_le_one_right hw ((div_le_one hr).mpr (hη.rate_le i))

/-- The Poisson mixture mean of the rescaled posterior expectation is D/R. -/
theorem posteriorRate_mean (hδ : 0 < δ) (hη : InBox δ R η) :
    HasSum (fun k => mass η k * posteriorRate η R k) (mean η / R) := by
  have hs := (hasSum_sum (s := univ) fun i _ =>
    (phi_hasSum (η.2 i)).mul_left (η.1 i * η.2 i)).div_const R
  simp only [mul_one] at hs
  refine hs.congr_fun fun k => ?_
  rw [posteriorRate, mul_sum, sum_div]
  apply sum_congr rfl
  intro i _
  rw [← mul_assoc, posterior, mul_div_cancel₀ _ (mass_pos hδ hη k).ne']
  ring

theorem posteriorRate_bias (hδ : 0 < δ) (hη : InBox δ R η) (τ : ℝ)
    (hn : 0 < n) (hR : R ≤ (n : ℝ)) (s : Bool) :
    |jointAvg (n := n) η τ (degreeAverage s (posteriorRate η R)) - rateTarget η R s| ≤
      |∑' k, biasConst R k| / n := by
  cases s with
  | true =>
    rw [degreeAverage_signed_mean]
    change |(0 : ℝ) - 0| ≤ _
    rw [sub_zero, abs_zero]
    positivity
  | false =>
    refine le_trans ?_ (div_le_div_of_nonneg_right (le_abs_self _) (Nat.cast_nonneg _))
    have he := degreeAverage_unsigned_mean hδ hη τ hn hR (posteriorRate_bound hδ hη)
    rw [(posteriorRate_mean hδ hη).tsum_eq] at he
    exact he

set_option maxHeartbeats 500000 in
theorem auxiliary_conditional_tail (hδ : 0 < δ) (hη : InBox δ R η)
    (hn : 0 < n) (ht : 0 ≤ t) (ht1 : t ≤ 1) (s : Bool)
    (x : Fin n → Label ℓ) (g : Graph n) :
    ∑ h : Fin n → Fin ℓ, (∏ i, posterior η (degree g i) (h i)) *
      (if t < |auxiliaryRate η R s x h - degreeAverage s (posteriorRate η R) x g|
        then (1 : ℝ) else 0) ≤ 2 * Real.exp (-(n * t ^ 2) / 16) := by
  let Z (i : Fin n) : ℝ := if s then (if (x i).2 then 1 else -1) else 1
  let f (i : Fin n) (j : Fin ℓ) := Z i * (η.2 j / R)
  let w (i : Fin n) := posterior η (degree g i)
  have hf (i : Fin n) (j : Fin ℓ) : |f i j| ≤ 1 := by
    have hy := hδ.trans_le (hη.rate j)
    have hr := hy.trans_le (hη.rate_le j)
    have hz : |Z i| = 1 := by unfold Z; split_ifs <;> norm_num
    rw [show f i j = Z i * (η.2 j / R) by rfl, abs_mul, hz, one_mul,
      abs_of_nonneg (div_nonneg hy.le hr.le)]
    exact (div_le_one hr).mpr (hη.rate_le j)
  have hmean : degreeAverage s (posteriorRate η R) x g =
      (∑ i, ∑ j, w i j * f i j) / n := by
    unfold degreeAverage posteriorRate
    simp only [w, f, Z, mul_sum]
    congr 1
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_left_comm _ _ _
  have hc := coordinate_tail (w := w) (f := f)
    (fun i j => (posterior_pos hδ hη (degree g i) j).le)
    (fun i => posterior_sum hδ hη (degree g i)) hf hn ht ht1
  rw [← hmean] at hc
  exact hc

end GraphClustering.Path
end
