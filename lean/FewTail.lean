module

public import FewPure
public import ReplicateHorizon

/-! One intercept controls all horizons and every retained weight array. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Probe GraphClustering.Angular GraphClustering.Replicate GraphClustering.Cycle GraphClustering.Cycle.Multi
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Few

variable {m n d j p : ℕ} {L b A c₀ l r V C ξ : ℝ} {levels ε : ℕ → ℝ}
variable {H : Fin m → Op n} {M : ℕ} {w y C₀ : ℝ}


def Controlled (b : ℝ) (H : Op n) := WeightOK H ∧ tr (H^4)/n ≤ b

def Excludes (m d n : ℕ) (b l L ξ : ℝ) :=
  ∀ p, Side n p b → ∀ H : Fin m → Op n, (∀ i, Controlled b (H i)) →
    (standard m n p).real {Z | ∃ j ∈ Icc 1 (last l n),
      shellBarrier m d L j < Replicate.score H j Z} ≤ ξ

theorem choose_weight (h : m < 2*d) :
    ∃ w : ℝ, 0 < w ∧ w ≤ 1 ∧ w*m ≤ slope m d := by
  have hs := positive h
  refine ⟨min 1 (slope m d / (m+1)), by positivity, min_le_left _ _, ?_⟩
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
      (by positivity : 0 ≤ min 1 (slope m d / (m+1)))).trans
    ((le_div_iff₀ (by positivity : (0:ℝ) < m+1)).mp (min_le_right _ _))

theorem y_range (h : m < 2*d) (hL : 1 ≤ L) (ht : L ≤ clock l n)
    (hn : 0 < n) (hj : j ∈ Icc 1 (last l n)) (hw : 0 < w) (hw' : w ≤ 1) :
    0 ≤ w * (L + slope m d * shellScale j) ∧
      w * (L + slope m d * shellScale j) ≤ (1+slope m d)*log n := by
  have hy := barriers h hL ht j hj
  rw [shellBarrier,ite_eq_right (by have := (mem_Icc.mp hj).1; omega)] at hy
  have hy0 : 0 ≤ L + slope m d * shellScale j :=
    add_nonneg (zero_le_one.trans hL) (mul_nonneg (positive h).le (Interval.s_nonneg j))
  refine ⟨mul_nonneg hw.le hy0,(mul_le_of_le_one_left hy0 hw').trans
    ((le_abs_self _).trans (hy.trans ?_))⟩
  exact mul_le_mul_of_nonneg_left (by linarith [clock_bound hn l])
    (add_nonneg zero_le_one (positive h).le)

theorem score_exclusion (h : m < 2*d) (hb : 1 ≤ b) (hl : Tendsto levels atTop (𝓝 1))
    (hξ : 0 < ξ) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ᶠ n in atTop, Excludes m d n b (levels n) L ξ := by
  obtain ⟨w,hw,hw',hw''⟩ := choose_weight h
  have hz := positive h
  obtain ⟨L,hL,hbound⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((exclusionBound_tendsto_zero (2*exp (3/2)) (slope m d) hw).eventually_le_const hξ)).exists
  let C := max b (m:ℝ)
  have hbc : b ≤ C := le_max_left _ _
  have hc := hb.trans hbc
  have hc₀ : 0 < 1+slope m d := by positivity
  refine ⟨L,hL,?_⟩
  filter_upwards [lemma22_uniform (M := fun n => 4^searchHorizon n)
      (L := fun n => log n) hc hc₀ searchError_decay,
    tendsto_natCast_atTop_atTop.eventually
      (tendsto_log_atTop.eventually (eventually_ge_atTop 1)),
    (clock_inf hl).eventually (eventually_ge_atTop L)] with n ho hn ht
  intro p hs H hH
  let _ : NeZero n := ⟨hs.hn.ne'⟩
  let _ : NeZero p := ⟨hs.hp.ne'⟩
  have hh : ∀ i, WeightOK (H i) := fun i => (hH i).1
  have h4 : ∀ i, tr (H i ^ 4)/n ≤ C := fun i => (hH i).2.trans hbc
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _))
    ((score_exclusion_le (standard m n p) (Replicate.score H) m (last (levels n) n)
      (by positivity) hw hz hw'' ?_).trans hbound)
  · rintro Z ⟨j,hj,hz'⟩
    refine ⟨j,hj,?_⟩
    rwa [shellBarrier,ite_eq_right (by have := (mem_Icc.mp hj).1; omega)] at hz'
  intro j hj
  have hu := (mem_Icc.mp hj).2.trans (last_search hs.hn (hL.trans ht))
  obtain ⟨hy,hy'⟩ := y_range h hL ht hs.hn hj hw hw'
  exact score_tail hh (Nat.pow_le_pow_right (by decide) hu) hw (hw'.trans hc)
    (le_max_right _ _) hy hy' (ho hn (noiseTerms p hh j) id (aspect hs hbc)
      (noise_hyp hh hs.hn hc h4 p _ j))

end GraphClustering.Few
end
