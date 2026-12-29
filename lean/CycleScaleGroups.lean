module
public import CycleSearchHorizon

/-! The exact two-coordinate moment hypothesis used for every candidate.
It suffices to regroup and bound the explicit finite Wick sums uniformly. -/
@[expose] public section
noncomputable section
open Real Filter Topology
namespace GraphClustering.Cycle.ScaleData

variable {n m p j h : ℕ} {K J : ℝ}

def diagramConstant (K J : ℝ) := 54 * countConstant (4*K*J)

def Grouped (A : Fin m → ScaleData n p) (j h : ℕ) (K J : ℝ) : Prop :=
  ∃ ρ : Type, Multi.Groups ρ (coordinates (4^h) A) Prod.fst signs (4^j) (searchOrder m n) K J (log n)

theorem moments_of_groups (m : ℕ) (hK : 0 ≤ K) (hJ : 0 ≤ J) :
    ∀ᶠ n : ℕ in atTop, ∀ {p j h : ℕ} [NeZero p] (A : Fin m → ScaleData n p),
      j ≤ searchHorizon n → Grouped A j h K J →
      DifferenceMoments A j h (diagramConstant K J) (m + 54) (searchError n) := by
  have ht := searchError_decay.const_mul (27 * countConstant (4*K*J) * (2*((m:ℝ)+54))^5)
  rw [mul_zero] at ht
  filter_upwards [searchError_decay.eventually_le_const zero_lt_one,
    ht.eventually_le_const (show (0:ℝ) < 1/2 by norm_num),
    tendsto_natCast_atTop_atTop.eventually (tendsto_log_atTop.eventually
      (eventually_ge_atTop 1)), eventually_gt_atTop 0] with n hy hc hn hn'
  intro p j h _ A hj hg
  obtain ⟨ρ,hg⟩ := hg
  let _ : NeZero n := ⟨hn'.ne'⟩
  have hcc : 0 ≤ countConstant (4*K*J) := by unfold countConstant; positivity
  have he := searchError_majorant hj
  have hx : cycleError (4^j) n (log n) ≤ 1 := he.trans
    ((le_mul_of_one_le_right (by unfold searchError cycleError; positivity)
      (one_le_pow₀ hn)).trans hy)
  have hs : 27 * (countConstant (4*K*J) * (searchOrder m n)^5 *
      cycleError (4^j) n (log n)) ≤ 1/2 := by
    have hl : 0 ≤ log n := zero_le_one.trans hn
    have hm : 0 ≤ searchOrder m n := by unfold searchOrder; positivity
    refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he
      (mul_nonneg hcc (pow_nonneg hm 5))) (by norm_num)) ?_
    unfold searchOrder
    convert hc using 1
    ring
  have hb := Multi.score_moments hg hn (by simpa using hx) hK hJ (by simpa using hs)
    (v := max 1 (compVar A j h)) le_rfl
  rw [Fintype.card_fin] at hb
  intro k hk hkn
  obtain ⟨hint,hv⟩ := hb k hk hkn
  refine ⟨hint,hv.trans ?_⟩
  have hp : 0 ≤ max 1 (compVar A j h) := zero_le_one.trans (le_max_left _ _)
  have hd : 0 ≤ diagramConstant K J := mul_nonneg (by norm_num) hcc
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply add_le_add le_rfl
  exact mul_le_mul_of_nonneg_left he (mul_nonneg hd (by positivity))

end GraphClustering.Cycle.ScaleData
end
