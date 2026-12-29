module

public import CycleTail
public import Horizon
public import Shells

/-! Appendix I. The one-dimensional comparison between a candidate score
and a pure-noise prefix, conditional on the information outside the noise. -/

@[expose] public section
noncomputable section

namespace GraphClustering.Cycle

open MeasureTheory Real Filter Topology

def searchPenalty (j : ℕ) : ℝ := 10 * (⌈log (1 + (j : ℝ)) / log 2⌉₊ : ℝ)

def searchTailBound (B y : ℝ) (m j h : ℕ) : ℝ :=
  2 * exp (3 / 2) * exp (3 * B / 2 - y) *
    exp (-(cycleTime m j - cycleTime m h) / 2) / (1 + (j : ℝ)) ^ 10

theorem searchPenalty_lower (j : ℕ) : 10 * log (1 + (j : ℝ)) ≤ searchPenalty j := by
  have hp : 0 < log 2 := log_pos (by norm_num)
  have hq : log 2 ≤ 1 := by
    have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    linarith
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 10)
  refine le_trans ?_ (Nat.le_ceil _)
  exact (le_div_iff₀ hp).mpr (mul_le_of_le_one_right
    (log_nonneg (by simp)) hq)

theorem searchPenalty_upper (j : ℕ) :
    searchPenalty j ≤ 10 * (log (1 + (j : ℝ)) / log 2 + 1) :=
  mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one
    (div_nonneg (log_nonneg (by simp)) (log_nonneg (by norm_num)))).le (by norm_num)

universe u

/-- Both signs in (59), uniformly over conditional laws, derived below from (64).
Allowing negative thresholds avoids imposing a lower bound on the slack. -/
def SearchTails (C C₀ a : ℝ) (n : ℕ) : Prop :=
  ∀ {A : Type u} [MeasurableSpace A] {P : Measure A} [IsProbabilityMeasure P]
    {S : A → ℝ} {v y σ : ℝ},
    0 ≤ a → 1 ≤ v → ScoreMomentEstimate P S (2 * C₀ * log n) v C a →
    |σ| = 1 → y ≤ C₀ * log n →
    P.real {ω | y ≤ σ * S ω} ≤ 2 * exp (3 / 2) * exp (v / 2 - y)

theorem eventually_search_tails {C C₀ : ℝ} (hC : 0 ≤ C) (hC₀ : 0 < C₀)
    {a : ℕ → ℝ} (ha : Tendsto (fun n => a n * (log n)^5) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, SearchTails.{u} C C₀ (a n) n := by
  filter_upwards [score_tails_of_moments hC hC₀ ha] with n ht
  intro A _ P _ S v y σ hn hv hm hσ hr
  rcases le_total 0 y with hy | hy
  · exact (ht hn hv hm hσ hy).2 hr
  · apply measureReal_le_one.trans
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_exp_iff.mpr (by norm_num)))
      (one_le_exp_iff.mpr (by linarith))

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {V N : Ω → ℝ} {n m j h : ℕ} {C C₀ a B v y b : ℝ}

private theorem tailBound_le {z : ℝ}
    (hz : z ≤ 3 * B / 2 - y - (cycleTime m j - cycleTime m h) / 2 - searchPenalty j) :
    2 * exp (3 / 2) * exp z ≤ searchTailBound B y m j h := by
  have hp : 0 < 1 + (j : ℝ) := by positivity
  have he : exp (10 * log (1 + (j : ℝ))) = (1 + (j : ℝ)) ^ 10 := by
    simpa only [Nat.cast_ofNat, exp_log hp] using exp_natCast_mul 10 (log (1 + (j : ℝ)))
  rw [searchTailBound, ← he, mul_assoc (2 * exp _), mul_div_assoc (2 * exp _),
    ← exp_add, ← exp_sub]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact exp_le_exp.mpr (by linarith only [hz, searchPenalty_lower j])

/-- The upper comparison is with the pure-noise prefix at the shell
index h. Only a scalar difference enters the moment estimate. -/
theorem SearchTails.upper (ht : SearchTails.{u} C C₀ a n) (ha : 0 ≤ a) (hB : 0 ≤ B)
    (hv : 1 ≤ v) (hv' : v ≤ cycleTime m j - cycleTime m h + B)
    (hb : b ≤ cycleTime m h + B)
    (hm : ScoreMomentEstimate μ (fun ω => V ω - b - N ω) (2 * C₀ * log n) v C a)
    (hr : cycleTime m j + searchPenalty j + y ≤ C₀ * log n) :
    μ.real {ω | N ω + y < V ω - cycleTime m j - searchPenalty j} ≤
      searchTailBound B y m j h := by
  have hnon : 0 ≤ cycleTime m h := by
    unfold cycleTime
    exact mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => by positivity)
  let z := cycleTime m j - cycleTime m h + searchPenalty j + y - B
  have hz : z ≤ C₀ * log n := by unfold z; linarith only [hr, hnon, hB]
  refine le_trans (measureReal_mono ?_) ((ht ha hv hm (σ := 1) abs_one hz).trans
    (tailBound_le ?_))
  · intro ω hω
    change N ω + y < V ω - cycleTime m j - searchPenalty j at hω
    change z ≤ 1 * (V ω - b - N ω)
    unfold z
    linarith only [hω, hb]
  · unfold z
    linarith only [hv']

/-- A near-truth candidate is compared with the pure-noise prefix at
the same scale. The second penalty makes the lower tails summable too. -/
theorem SearchTails.lower (ht : SearchTails.{u} C C₀ a n) (ha : 0 ≤ a) (hB : 0 ≤ B)
    (hv : 1 ≤ v) (hv' : v ≤ B) (hb : cycleTime m j - B ≤ b)
    (hm : ScoreMomentEstimate μ (fun ω => V ω - b - N ω) (2 * C₀ * log n) v C a)
    (hr : searchPenalty j + y ≤ C₀ * log n) :
    μ.real {ω | V ω - cycleTime m j - searchPenalty j < N ω - 2 * searchPenalty j - y} ≤
      searchTailBound B y m j j := by
  let z := searchPenalty j + y - B
  have hz : z ≤ C₀ * log n := (sub_le_self _ hB).trans hr
  refine le_trans (measureReal_mono ?_) ((ht ha hv hm (σ := -1) (by norm_num) hz).trans
    (tailBound_le ?_))
  · intro ω hω
    change V ω - cycleTime m j - searchPenalty j < N ω - 2 * searchPenalty j - y at hω
    change z ≤ -1 * (V ω - b - N ω)
    unfold z
    linarith only [hω, hb]
  · unfold z
    linarith only [hv']

end GraphClustering.Cycle
end
