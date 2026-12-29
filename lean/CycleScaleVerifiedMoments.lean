module

public import CycleSearchHorizon
public import CycleDiagMoments
public import CycleDiagUniform

/-! Applying Lemma 22 to the signed difference of the candidate score
and its pure-noise prefix, using the same noise in each replicate. -/

@[expose] public section
noncomputable section
open Real Filter Topology Finset
namespace GraphClustering.Cycle.ScaleData

variable {K : ℝ}

def comparisonConstant (m : ℕ) (K : ℝ) := 8 * Diag.constant (max (exp K) (2 * m))

theorem comparisonConstant_nonneg (m : ℕ) (hK : 1 ≤ K) :
    0 ≤ comparisonConstant m K :=
  mul_nonneg (by norm_num) (Diag.constant_nonneg
    ((one_le_exp_iff.mpr (zero_le_one.trans hK)).trans (le_max_left _ _)))

private theorem signs_sum (m : ℕ) : ∑ i : Fin m × Bool, |signs i| = 2 * (m : ℝ) := by
  simp [Fintype.sum_prod_type, signs, mul_comm]
  ring

/-- The threshold for n is independent of the matrices, the dimensions
of the feature vectors, and both prefix lengths. -/
theorem moments_of_hyp (m : ℕ) (hK : 1 ≤ K) :
    ∀ᶠ n : ℕ in atTop, ∀ {p j h : ℕ} [NeZero p] (A : Fin m → ScaleData n p),
      j ≤ searchHorizon n → Diag.Aspect (Fin n) (Fin p) K →
      (∀ i, Diag.Hyp (4^j) K (log n) (coordinates (4^h) A i)) →
      DifferenceMoments A j h (comparisonConstant m K) (m + 54) (searchError n) := by
  let U := max (exp K) (2 * m)
  have hU : 1 ≤ U := (one_le_exp_iff.mpr (zero_le_one.trans hK)).trans (le_max_left _ _)
  have hD := Diag.constant_nonneg hU
  have ht := searchError_decay.const_mul (Diag.constant U * (2*((m:ℝ)+54))^5)
  rw [mul_zero] at ht
  filter_upwards [searchError_decay.eventually_le_const zero_lt_one,
    ht.eventually_le_const (show (0:ℝ) < 1/2 by norm_num),
    tendsto_natCast_atTop_atTop.eventually (tendsto_log_atTop.eventually
      (eventually_ge_atTop 1)), eventually_gt_atTop 0] with n hy hc hn hn'
  intro p j h _ A hj har hA
  let _ : NeZero n := ⟨hn'.ne'⟩
  have he := searchError_majorant hj
  have hx : cycleError (4^j) (Fintype.card (Fin n)) (log n) ≤ 1 := by
    rw [Fintype.card_fin]
    exact he.trans ((le_mul_of_one_le_right (by unfold searchError cycleError; positivity)
      (one_le_pow₀ hn)).trans hy)
  have hs : Diag.constant U * (searchOrder m n)^5 *
      cycleError (4^j) (Fintype.card (Fin n)) (log n) ≤ 1/2 := by
    rw [Fintype.card_fin]
    have hl : 0 ≤ log n := zero_le_one.trans hn
    have hm : 0 ≤ searchOrder m n := by unfold searchOrder; positivity
    refine (mul_le_mul_of_nonneg_left he (mul_nonneg hD (pow_nonneg hm 5))).trans ?_
    unfold searchOrder
    convert hc using 1
    ring
  have hu : exp K ≤ U := le_max_left _ _
  have hb := Diag.Estimate.moments (Diag.estimate hU) hU hD (coordinates (4^h) A) Prod.fst signs
    hn (har.exp.mono hu) (fun i => ((hA i).bounds hK hn hx).mono hu hn) hx hs
    ((signs_sum m).trans_le (le_max_right _ _)) (v := max 1 (compVar A j h)) le_rfl
  rw [Fintype.card_fin] at hb
  intro k hk hkn
  obtain ⟨hint,hv⟩ := hb k hk hkn
  refine ⟨hint,hv.trans ?_⟩
  have hp : 0 ≤ max 1 (compVar A j h) := zero_le_one.trans (le_max_left _ _)
  have hd := comparisonConstant_nonneg m hK
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply add_le_add le_rfl
  exact mul_le_mul_of_nonneg_left he (mul_nonneg hd (by positivity))

end GraphClustering.Cycle.ScaleData
end
