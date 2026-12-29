module

public import CycleSearch

/-! Apply the two scalar comparisons simultaneously under any conditional
law with the moment estimates (64). The bound allows the upper search to
extend beyond the shorter, near-truth search. -/

@[expose] public section
noncomputable section

namespace GraphClustering.Cycle

open MeasureTheory Real Filter Topology

universe u w

variable {m d n j : ℕ} {A B C T a : ℝ}

def searchSlack (T : ℝ) := 4 * log (1 + T)

def searchOrder (m n : ℕ) : ℝ := 2 * ((m : ℝ) + 54) * log n

private theorem half_le_log_two : 1 / 2 ≤ log 2 := by
  have h := le_log_one_add_of_nonneg (show (0:ℝ) ≤ 1 by norm_num)
  rw [show (1:ℝ) + 1 = 2 by norm_num] at h
  linarith

private theorem shell_index_le {r : ℝ} (h : shellScale j ≤ r) : (j : ℝ) ≤ 2 * r := by
  unfold shellScale at h
  linarith only [h, mul_le_mul_of_nonneg_left half_le_log_two (Nat.cast_nonneg (α := ℝ) j)]

private theorem penalty_le_log (j : ℕ) :
    searchPenalty j ≤ 10 * (2 * log (1 + (j : ℝ)) + 1) := by
  have h₀ : 0 ≤ log (1 + (j : ℝ)) := log_nonneg (by simp)
  have hq : log (1 + (j : ℝ)) / log 2 ≤ 2 * log (1 + (j : ℝ)) := by
    rw [div_le_iff₀ (log_pos (by norm_num : (1:ℝ) < 2))]
    linarith only [mul_le_mul_of_nonneg_left half_le_log_two h₀]
  linarith only [hq, searchPenalty_upper j]

/-- A common moment horizon for all the thresholds in both comparisons. -/
theorem search_threshold_le (m : ℕ) (hT : 1 ≤ T) (hr : T ≤ log n)
    (hj : shellScale j ≤ log n) :
    cycleTime m j + searchPenalty j + searchSlack T ≤ ((m : ℝ) + 54) * log n := by
  have ht := mul_le_mul_of_nonneg_left hj (Nat.cast_nonneg (α := ℝ) m)
  have hj' := shell_index_le hj
  have hl := log_le_sub_one_of_pos (by positivity : 0 < 1 + (j : ℝ))
  have hu := log_le_sub_one_of_pos (by linarith : 0 < 1 + T)
  unfold shellScale at ht
  unfold searchSlack
  linarith only [ht, (cycleTime_bounds m j).2, hj', hl, hu, hr, hT, penalty_le_log j]

/-- The lower comparisons lose at most a constant times log(1+T),
even when the largest scale in the full search grows much faster than T. -/
theorem search_lower_slack (hT : 1 ≤ T) (hj : shellScale j ≤ T) :
    2 * searchPenalty j + searchSlack T ≤ 124 * log (1 + T) := by
  have h₁ := log_le_log (by norm_num : (0:ℝ) < 2) (show 2 ≤ 1 + T by linarith)
  have h₂ := log_le_log (by positivity : 0 < 1 + (j : ℝ))
    (show 1 + (j : ℝ) ≤ (1 + T)^2 by nlinarith only [shell_index_le hj, sq_nonneg T])
  rw [log_pow, Nat.cast_ofNat] at h₂
  unfold searchSlack
  linarith only [h₁, h₂, half_le_log_two, penalty_le_log j]

theorem searchSlack_tendsto : Tendsto searchSlack atTop atTop := by
  have h : Tendsto (fun T : ℝ => 1 + T) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one) tendsto_id
  exact (Real.tendsto_log_atTop.comp h).const_mul_atTop (by norm_num : (0:ℝ) < 4)

private theorem search_scale_mono {J : ℕ} (hj : j ∈ Finset.Icc 1 J) :
    shellScale j ≤ shellScale J :=
  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.mem_Icc.mp hj).2)
    (log_nonneg (by norm_num))

variable {Ω : Type u} [MeasurableSpace Ω] {ι : Type w}

def searchTooHigh (m K : ℕ) (T : ℝ) (L : ℕ → ℕ → Finset ι)
    (V : ℕ → ι → Ω → ℝ) (N : ℕ → Ω → ℝ) : Set Ω :=
  {ω | ∃ j ∈ Finset.Icc 1 K, ∃ h ∈ Finset.range (j+1), ∃ g ∈ L j h,
    N h ω + searchSlack T < V j g ω - cycleTime m j - searchPenalty j}

def searchTooLow (m J : ℕ) (T : ℝ) (U N : ℕ → Ω → ℝ) : Set Ω :=
  {ω | ∃ j ∈ Finset.Icc 1 J,
    U j ω - cycleTime m j - searchPenalty j < N j ω - 124 * log (1 + T)}

variable {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Every candidate in every list, using its own noise-prefix length h. -/
theorem SearchTails.list_upper (ht : SearchTails.{u} C (m + 54) a n)
    (ha : 0 ≤ a) (hA : 0 ≤ A) (hB : 0 ≤ B) (hT : 1 ≤ T) (hr : T ≤ log n)
    (hm : m = 2 * d) {K : ℕ} (hK : shellScale K ≤ log n)
    (L : ℕ → ℕ → Finset ι) (V : ℕ → ι → Ω → ℝ) (N : ℕ → Ω → ℝ)
    (hcard : ∀ j ∈ Finset.Icc 1 K, ∀ h ∈ Finset.range (j+1),
      ((L j h).card : ℝ) ≤ A * exp (d * (shellScale j - shellScale h)))
    (hup : ∀ j ∈ Finset.Icc 1 K, ∀ h ∈ Finset.range (j+1), ∀ g ∈ L j h,
      ∃ b v : ℝ, 1 ≤ v ∧ v ≤ cycleTime m j - cycleTime m h + B ∧
        b ≤ cycleTime m h + B ∧
        ScoreMomentEstimate μ (fun ω => V j g ω - b - N h ω) (searchOrder m n) v C a) :
    μ.real (searchTooHigh m K T L V N) ≤ searchListBound A B (searchSlack T) d := by
  refine search_union_le K L (fun j h g =>
    {ω | N h ω + searchSlack T < V j g ω - cycleTime m j - searchPenalty j})
      hm hA hcard ?_
  intro j hj h hh g hg
  obtain ⟨b, v, hv, hv', hb, hw⟩ := hup j hj h hh g hg
  exact ht.upper ha hB hv hv' hb hw
    (search_threshold_le m hT hr ((search_scale_mono hj).trans hK))

/-- One near-truth candidate U at every scale through J. -/
theorem SearchTails.list_lower (ht : SearchTails.{u} C (m + 54) a n)
    (ha : 0 ≤ a) (hB : 0 ≤ B) (hT : 1 ≤ T) (hr : T ≤ log n)
    {J : ℕ} (hJ : shellScale J ≤ T) (U N : ℕ → Ω → ℝ)
    (hlo : ∀ j ∈ Finset.Icc 1 J, ∃ b v : ℝ, 1 ≤ v ∧ v ≤ B ∧
      cycleTime m j - B ≤ b ∧
      ScoreMomentEstimate μ (fun ω => U j ω - b - N j ω) (searchOrder m n) v C a) :
    μ.real (searchTooLow m J T U N) ≤ searchListBound 1 B (searchSlack T) 0 := by
  refine search_single_le (m := m) J (fun j =>
    {ω | U j ω - cycleTime m j - searchPenalty j < N j ω - 124 * log (1 + T)}) ?_
  intro j hj
  obtain ⟨b, v, hv, hv', hb, hw⟩ := hlo j hj
  have hs := (search_scale_mono hj).trans hJ
  have hp := search_threshold_le m hT hr (hs.trans hr)
  have hc : 0 ≤ cycleTime m j := by
    unfold cycleTime
    exact mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => by positivity)
  refine le_trans (measureReal_mono ?_) (ht.lower ha hB hv hv' hb hw
    (y := searchSlack T) (by linarith only [hp, hc]))
  intro ω hω
  change U j ω - cycleTime m j - searchPenalty j < N j ω - 124 * log (1 + T) at hω
  change U j ω - cycleTime m j - searchPenalty j < N j ω - 2 * searchPenalty j - searchSlack T
  linarith only [hω, search_lower_slack hT hs]

/-- Appendix I, Step 2, through the simultaneous comparison event.
Both lists and the conditional law may depend on n and on all the
conditioning data. Only the constants and the two asymptotic scales are
fixed in advance. The required moment estimate is (64), for the specified
scalar differences. -/
theorem eventually_search_comparison {a T : ℕ → ℝ} (hm : m = 2 * d)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (ha : Tendsto (fun n => a n * (log n)^5) atTop (𝓝 0))
    (hT : Tendsto T atTop atTop) (hr : ∀ᶠ n in atTop, T n ≤ log n)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ {X : Type u} [MeasurableSpace X] {P : Measure X}
      [IsProbabilityMeasure P] {I : Type w} {J K : ℕ}
      (L : ℕ → ℕ → Finset I) (V : ℕ → I → X → ℝ) (U N : ℕ → X → ℝ),
      0 ≤ a n → shellScale J ≤ T n → shellScale K ≤ log n →
      (∀ j ∈ Finset.Icc 1 K, ∀ h ∈ Finset.range (j+1),
        ((L j h).card : ℝ) ≤ A * exp (d * (shellScale j - shellScale h))) →
      (∀ j ∈ Finset.Icc 1 K, ∀ h ∈ Finset.range (j+1), ∀ g ∈ L j h,
        ∃ b v : ℝ, 1 ≤ v ∧ v ≤ cycleTime m j - cycleTime m h + B ∧
          b ≤ cycleTime m h + B ∧
          ScoreMomentEstimate P (fun ω => V j g ω - b - N h ω) (searchOrder m n) v C (a n)) →
      (∀ j ∈ Finset.Icc 1 J, ∃ b v : ℝ, 1 ≤ v ∧ v ≤ B ∧
        cycleTime m j - B ≤ b ∧
        ScoreMomentEstimate P (fun ω => U j ω - b - N j ω) (searchOrder m n) v C (a n)) →
      P.real (searchTooHigh m K (T n) L V N ∪ searchTooLow m J (T n) U N) < ε := by
  have ht := eventually_search_tails.{u} hC (show 0 < (m : ℝ) + 54 by positivity) ha
  have hs := searchSlack_tendsto.comp hT
  have hhi := (searchListBound_tendsto A B d).comp hs
  have hlo := (searchListBound_tendsto 1 B 0).comp hs
  filter_upwards [ht, hT.eventually (eventually_ge_atTop 1), hr,
    hhi.eventually (gt_mem_nhds (half_pos hε)), hlo.eventually (gt_mem_nhds (half_pos hε))]
    with n ht' h1 hr' hh hl
  intro X _ P _ I J K L V U N hn hJ hK hc hV hU
  have hu := ht'.list_upper hn hA hB h1 hr' hm hK L V N hc hV
  have hd := ht'.list_lower hn hB h1 hr' hJ U N hU
  exact (measureReal_union_le _ _).trans_lt
    ((add_lt_add (hu.trans_lt hh) (hd.trans_lt hl)).trans_eq (add_halves ε))

omit [MeasurableSpace Ω] in
/-- If the winner has an early prefix (including the choice at zero),
the early maximum is close to the late maximum. The only selection facts
used here are that the winner is an eligible entry and dominates the
near-truth candidates. Thus arbitrary ties are allowed. -/
theorem search_prefix_maxima {K J l : ℕ} (hl : 1 ≤ l) (hlJ : l ≤ J) (hT : 0 ≤ T)
    {L : ℕ → ℕ → Finset ι} {V : ℕ → ι → Ω → ℝ} {U N : ℕ → Ω → ℝ} {ω : Ω} {r : ℝ}
    (hgood : ω ∉ searchTooHigh m K T L V N ∪ searchTooLow m J T U N)
    (hwin : ∀ j ∈ Finset.Icc 1 J, U j ω - cycleTime m j - searchPenalty j ≤ r)
    (hearly : r = N 0 ω ∨ ∃ j ∈ Finset.Icc 1 K, ∃ h ∈ Finset.range (j+1), h ≤ l ∧
      ∃ g ∈ L j h, r = V j g ω - cycleTime m j - searchPenalty j) :
    (Finset.Icc l J).sup' (Finset.nonempty_Icc.mpr hlJ) (fun k => N k ω) ≤
      (Finset.Icc 0 l).sup' (Finset.nonempty_Icc.mpr (Nat.zero_le _)) (fun h => N h ω) +
        128 * log (1 + T) := by
  have he : ∃ h ∈ Finset.Icc 0 l, r ≤ N h ω + searchSlack T := by
    rcases hearly with hr | ⟨j,hj,h,hh,hle,g,hg,rfl⟩
    · refine ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩, ?_⟩
      rw [hr]
      exact le_add_of_nonneg_right
        (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (log_nonneg (le_add_of_nonneg_right hT)))
    · exact ⟨h, Finset.mem_Icc.mpr ⟨Nat.zero_le _, hle⟩, le_of_not_gt fun hu =>
        hgood (Or.inl ⟨j,hj,h,hh,g,hg,hu⟩)⟩
  obtain ⟨h, hh, hr⟩ := he
  have hmax := Finset.le_sup' (fun k => N k ω) hh
  apply Finset.sup'_le
  intro k hk
  have hk' : k ∈ Finset.Icc 1 J := Finset.mem_Icc.mpr
    ⟨hl.trans (Finset.mem_Icc.mp hk).1, (Finset.mem_Icc.mp hk).2⟩
  have hu : N k ω - 124 * log (1 + T) ≤ U k ω - cycleTime m k - searchPenalty k :=
    le_of_not_gt fun hbad => hgood (Or.inr ⟨k,hk',hbad⟩)
  unfold searchSlack at hr
  linarith only [hu, hwin k hk', hr, hmax]

end GraphClustering.Cycle
end
