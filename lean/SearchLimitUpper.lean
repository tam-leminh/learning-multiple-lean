module

public import SearchLimitLower
public import ReplicateHorizon
public import CycleScaleVerified

/-! Conditional upper bound for the original search lists, with the common residual process. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.GaussianPath
open scoped Topology NNReal ENNReal Classical
namespace GraphClustering.SearchLimit

open GraphClustering.Cycle GraphClustering.Cycle.ScaleData GraphClustering.Replicate

variable {m n p d : ℕ} {K B C α ε : ℝ} {levels : ℕ → ℝ}


theorem rounded_scale (hn : 1 ≤ log n / 6) : shellScale (searchHorizon n) ≤ log n := by
  have hu := hn.trans (roundedTime_bounds n).1
  have hh := rpow_le_self_of_one_le hu (by norm_num : (1/4:ℝ) ≤ 1)
  have hl : 0 < log 2 := log_pos (by norm_num)
  have h := (le_div_iff₀ hl).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr hh) hl.le))
  unfold shellScale searchHorizon boundaryHorizon
  have hr := (roundedTime_bounds n).2
  have hp : 0 ≤ roundedTime n := zero_le_one.trans hu
  linarith [rpow_nonneg hp (1/4:ℝ),log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

def earlyWinner {I : Type} {Ω : Type} (m l J k : ℕ)
    (L : ℕ → ℕ → Finset I) (V : ℕ → I → Ω → ℝ) (U : ℕ → Ω → ℝ) :=
  {ω | ∃ r : ℝ, (∀ j ∈ Icc 1 J, U j ω - cycleTime m j - searchPenalty j ≤ r) ∧
     (r = 0 ∨ ∃ j ∈ Icc 1 k, ∃ h ∈ range (j+1), h ≤ l ∧
        ∃ g ∈ L j h, r = V j g ω - cycleTime m j - searchPenalty j)}

theorem early_subset {I : Type} {l J k : ℕ} {t : ℝ} (hl : 1 ≤ l)
    (hl' : l ≤ J) (ht : 0 ≤ t) (L : ℕ → ℕ → Finset I) (V : ℕ → I → ScaleData.Sample m n p → ℝ)
    (U : ℕ → ScaleData.Sample m n p → ℝ) (G : Fin m → Path.Mat n) :
    earlyWinner m l J k L V U ⊆
      (searchTooHigh m k t L V (residual G) ∪ searchTooLow m J t U (residual G)) ∪
      near l J (128 * log (1 + t)) (residual G) := by
  rintro ω ⟨r,hw,he⟩
  by_cases h : ω ∈ searchTooHigh m k t L V (residual G) ∪ searchTooLow m J t U (residual G)
  · exact Or.inl h
  right
  simp only [near,Set.mem_ofPred_eq,maximum_eq hl',maximum_eq (Nat.zero_le l)]
  exact search_prefix_maxima hl hl' ht h hw (he.imp_left fun h₀ => h₀.trans (residual_zero G ω).symm)

/-- Appendix I, Step 2. The conditional bound includes the scalar comparisons
for every list and the Brownian limit for the common residuals. A winner
at zero and all tie choices are included. -/
theorem early_winner_bound (hm : 0 < m) (hd : m = 2*d)
    (ht : Tendsto levels atTop (𝓝 1)) (hK : 1 ≤ K) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hα : 0 < α) (hα' : α < 1) (c : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ {p : ℕ} [NeZero p] {I : Type}
      (L : ℕ → ℕ → Finset I) (V : ℕ → I → ScaleData.Sample m n p → ℝ)
      (U : ℕ → ScaleData.Sample m n p → ℝ) (G : Fin m → Path.Mat n),
      Diag.Aspect (Fin n) (Fin p) K → (∀ i, (G i).IsSymm) →
      (∀ i, (G i ^ 2).trace = (n:ℝ)) → (∀ i, (G i ^ 4).trace ≤ K*n) →
      (∀ j ∈ Icc 1 (searchHorizon n), ∀ h ∈ range (j+1),
        ((L j h).card : ℝ) ≤ C * exp (d * (shellScale j - shellScale h))) →
      (∀ j ∈ Icc 1 (searchHorizon n), ∀ h ∈ range (j+1), ∀ g ∈ L j h,
        MatchHyp K B m n p j h (V j g) (residual G h) false) →
      (∀ j ∈ Icc 1 (last (levels n) n),
        MatchHyp K B m n p j j (U j) (residual G j) true) →
      (ScaleData.law m n p).real (earlyWinner m (upperSplit α c (clock (levels n) n))
        (last (levels n) n) (searchHorizon n) L V U) < (2 / π) * arcsin √α + ε := by
  have hT := clock_inf ht
  have hr : ∀ᶠ n in atTop, clock (levels n) n ≤ log n := by
    filter_upwards [clock_range levels,hT.eventually (eventually_ge_atTop 1)] with n hn hh
    linarith
  have h₁ := critical_comparison_hyp hd hK hB hC hT hr (half_pos hε)
  have h₂ := residual_upper hm hT (clock_range levels) hK hα hα' c 128 (half_pos hε)
  filter_upwards [h₁,h₂,hT.eventually (eventually_ge_atTop 1),
    upper_split_range hT hα hα' c,eventually_gt_atTop 0] with n hcmp hmax h1 hs hn
  intro p _ I L V U G ha hg hg₂ hg₄ hcard hall hone
  have hsum := hcmp L V U (residual G) (last_search hn h1) le_rfl (Replicate.last_scale h1)
    (rounded_scale (h1.trans (clock_bound hn _))) hcard hall hone
  have hp := (abs_lt.mp (hmax ha G hg hg₂ hg₄)).2
  let _ : IsProbabilityMeasure (ScaleData.law m n p) := Coupling.blocks_prob (Fin m) n (Fin p)
  refine (measureReal_mono (early_subset hs.1 hs.2.le (zero_le_one.trans h1) L V U G)).trans_lt
    ((measureReal_union_le _ _).trans_lt ?_)
  exact (add_lt_add hsum (sub_lt_iff_lt_add.mp hp)).trans_eq (by ring)

end GraphClustering.SearchLimit
end
