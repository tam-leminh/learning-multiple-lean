module

public import RiskIntervalsLast

/-! Lemma 12(ii), Step 3. Retain the 1/T gain on every nonterminal shell, with one tolerance independent of all observation laws. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory
open scoped Classical Topology ENNReal NNReal RealInnerProductSpace ProbabilityTheory
namespace GraphClustering.RiskIntervals

open Replicate GraphClustering.Interval

variable {m d J n : ℕ} {a T H R V ε γ : ℝ}

theorem split_charge (he : 0 < ε) (hH : 0 < H) (hR : 0 < R) (hV : 0 < V)
    (hT : 0 ≤ T) (m n d J : ℕ) (κ : ℕ → ℝ) :
    (∑ j ∈ range (J+1), price m n J T H R 0 κ j * amount V d ε j) ≤
      H*V * (∑ j ∈ range J, Interval.term m d j (κ j) ε) +
      R*V * (lastTerm m d J T (κ J) 0 + ((n:ℝ)^2)⁻¹) := by
  rw [sum_range_succ,mul_sum]
  refine add_le_add (sum_le_sum ?_) (last_charge hR hV hT m n d J H 0 κ)
  intro j hj
  exact shell_charge (mem_range.mp hj) he hH hV m n d T R 0 κ

theorem choose_tolerance (hm : m = 2*d) (ha : 100 + 8*(m:ℝ) ≤ a)
    (hH : 0 < H) (R : ℝ) (hV : 0 < V) (hγ : 0 < γ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ᶠ n : ℕ in atTop,
      let T := clock 1 n
      let J := last 1 n
      H/T * V * (∑ j ∈ range J, Interval.term m d j (Paired.cutoff 0 a j) ε) +
        R*V * (lastTerm m d J T (Paired.cutoff 0 a J) 0 + ((n:ℝ)^2)⁻¹) ≤ γ/T := by
  have ha' : 100 ≤ a := by linarith [Nat.cast_nonneg (α := ℝ) m]
  obtain ⟨ε,hε,hε',hsmall⟩ := small_series hm ha'
    (show 0 < (γ/2)/(H*V) by positivity)
  refine ⟨ε,hε,hε',?_⟩
  filter_upwards [last_budget hm ha R V (half_pos hγ),
    time_inf.eventually (eventually_gt_atTop 0)] with n hn ht
  dsimp only
  refine (add_le_add (mul_le_mul_of_nonneg_left (hsmall (last 1 n)) (by positivity))
    hn).trans_eq ?_
  field_simp
  ring

theorem small_total (hm : m = 2*d) (ha : 100 + 8*(m:ℝ) ≤ a)
    (hH : 0 < H) (hR : 0 < R) (hV : 0 < V) (hγ : 0 < γ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ᶠ n : ℕ in atTop,
      ∀ {Θ Ω ι : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω]
        {μ : Measure Θ} [IsProbabilityMeasure μ] {Q : Measure Ω} {c : Θ → ℝ}
        {gap : Θ → Θ → ℝ} {B : IntervalPartition ι ε} {L : Θ → Ω → ℝ≥0∞} {D : ι → Ω → ℝ≥0∞},
      Prior μ c gap d V → Dominated μ Q c B L D → (∀ᵐ x ∂μ, Measurable (L x)) →
      (∀ᵐ x ∂μ, ∀ᵐ y ∂μ, Estimates (product Q L x y) m n (last 1 n) (gap x y)
        (clock 1 n) (Paired.cutoff 0 a) (H / clock 1 n) R 0) →
      total Q D ≤ ENNReal.ofReal (γ / clock 1 n) := by
  obtain ⟨ε,hε,hε',h⟩ := choose_tolerance hm ha hH R hV hγ
  refine ⟨ε,hε,hε',?_⟩
  filter_upwards [h,time_inf.eventually (eventually_ge_atTop 16)] with n hn ht
  intro Θ Ω ι _ _ μ _ Q c gap B L D hprior hdom hmL hE
  have ht' : 0 < clock 1 n := by linarith
  have hH' := div_pos hH ht'
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal
    ((split_charge hε hH' hR hV ht'.le m n d (last 1 n) (Paired.cutoff 0 a)).trans hn))
  refine Interval.integrated hprior hdom hmL hε hε'
    (fun j _ => (price_pos ht'.le hH' hR m n (last 1 n) 0 (Paired.cutoff 0 a) j).le) ?_
  filter_upwards [hE] with x hx
  exact hx.mono fun _ hy => priced hy (cutoff_zero a) (last_ge ht)

end GraphClustering.RiskIntervals
end
