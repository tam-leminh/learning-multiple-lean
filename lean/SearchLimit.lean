module

public import SearchLimitPrefix
public import SearchLimitTight

/-! Uniform Brownian comparisons for the cycle scores of Lemmas 7 and 11. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.GaussianPath
open scoped Topology NNReal ENNReal Classical
namespace GraphClustering.SearchLimit

open GraphClustering.Cycle GraphClustering.Coupling

variable {m : ℕ} {δ ε α C q : ℝ} {T : ℕ → ℝ}


theorem prefix_count (m : ℕ) (hT : Tendsto T atTop atTop) :
    ∀ᶠ n in atTop,
      (Fintype.card (Fin (boundaryHorizon (T n) + 1) × Fin m) : ℝ) ≤
        exp (1 * eighth (T n)) := by
  have hh := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/8)).bound
    (by norm_num : (0:ℝ) < 1/2)
  have hs := (boundaryHorizon_scale_tendsto hT).eventually_lt_const (by norm_num : (1:ℝ) < 2)
  filter_upwards [hT.eventually hh,hs,hT.eventually (eventually_gt_atTop 1),
    hT.eventually (eventually_ge_atTop ((2 / log 2 + 1) * m))] with n hl hn ht hm
  have hp : 0 < T n := zero_lt_one.trans ht
  have hu : (boundaryHorizon (T n) : ℝ) < (2 / log 2) * T n := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
    exact (div_lt_iff₀ hp).mp hn
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < T n^(1/8:ℝ))] at hl
  have hh : 2 * log (T n) ≤ eighth (T n) := by
    unfold eighth
    linarith [(le_abs_self _).trans hl]
  simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_add_one,one_mul]
  refine le_trans ?_ (exp_le_exp.mpr hh)
  rw [two_mul,exp_add,exp_log hp]
  calc
    _ ≤ (2 / log 2 * T n + T n) * m := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = ((2 / log 2 + 1) * m) * T n := by ring
    _ ≤ T n * T n := mul_le_mul_of_nonneg_right hm hp.le

theorem error_zero (C : ℝ) (hT : Tendsto T atTop atTop) :
    Tendsto (fun n => coefficient C 1 * exp (-1 * quarter (T n) / 4)) atTop (𝓝 0) := by
  have hh := (((reserve_inf zero_lt_one).comp hT).atTop_div_const
    (by norm_num : (0:ℝ) < 4))
  have ht := (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hh)).const_mul (coefficient C 1)
  simpa only [Function.comp_apply,reserve,neg_mul,one_mul,neg_div,mul_zero] using ht

/-- Corollary 23 gives both types of scores a matched grid law. Matrices can
vary by replicate. A single event controls the discrepancy of all prefixes. -/
theorem matched_prefixes (m : ℕ) (hT : Tendsto T atTop atTop)
    (ht : ∀ᶠ n in atTop, T n ≤ log n / 6) (hC : 1 ≤ C) (hq : 0 ≤ q) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ {κ : Type} [Fintype κ] [Nonempty κ]
      (A : PrefixArray m n (boundaryHorizon (T n)) κ), Diag.Aspect (Fin n) κ C →
      (∀ i, Diag.Hyp (4 ^ boundaryHorizon (T n)) C ((log n)^q) (A i)) →
      Prefix (4 ^ boundaryHorizon (T n)) A Fin.val →
      Matched m (boundaryHorizon (T n)) (blocks (Fin m) n κ) (centered A) m δ ∧
      Matched m (boundaryHorizon (T n)) (blocks (Fin m) n κ) (pure A) m δ := by
  have hh := corollary23_rate zero_lt_one hC hq 1 hT ht
  filter_upwards [hh,prefix_count m hT,(error_zero C hT).eventually_lt_const hδ,
      eventually_gt_atTop 0] with n hn hs he hp
  intro κ _ _ A hasp hd hpre
  let _ : NeZero n := ⟨hp.ne'⟩
  have hc : cutoff 1 (T n) = 4 ^ boundaryHorizon (T n) := by rw [cutoff,horizon_one]
  rw [← hc] at hd hpre
  obtain ⟨ρ,hρ,hf⟩ := hn A Prod.snd hasp hd hs
  exact prefix_match_both hpre hρ ((hf 1 zero_lt_one).trans he.le)

/-- Lean Lemma 7, Appendix I. The exact early versus late event for the centered
prefixes has the arcsine limit. Both the ceiling shift and the slack coefficient
may be arbitrary fixed real numbers. -/
theorem centered_comparison (hm : 0 < m) (hT : Tendsto T atTop atTop)
    (ht : ∀ᶠ n in atTop, T n ≤ log n / 6) (hC : 1 ≤ C) (hq : 0 ≤ q)
    (hα : 0 < α) (hα' : α < 1) (c D : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ {κ : Type} [Fintype κ] [Nonempty κ]
      (A : PrefixArray m n (boundaryHorizon (T n)) κ), Diag.Aspect (Fin n) κ C →
      (∀ i, Diag.Hyp (4 ^ boundaryHorizon (T n)) C ((log n)^q) (A i)) →
      Prefix (4 ^ boundaryHorizon (T n)) A Fin.val →
      |(blocks (Fin m) n κ).real (near (upperSplit α c (T n)) (boundaryHorizon (T n))
          (D * log (1+T n)) (centered A)) - (2 / π) * arcsin √α| < ε := by
  filter_upwards [matched_prefixes m hT ht hC hq (half_pos hε),
    upper_uniform.{0} hm hT hα hα' c D (Nat.cast_nonneg m) hε] with n hn hu
  intro κ _ _ A h₁ h₂ h₃
  exact hu _ _ (hn A h₁ h₂ h₃).1

/-- Lemma 11 and the shrinking-tolerance lower bound. The late grid starts
at the successor of the floor split. -/
theorem pure_comparison (hm : 0 < m) (hT : Tendsto T atTop atTop)
    (ht : ∀ᶠ n in atTop, T n ≤ log n / 6) (hC : 1 ≤ C) (hq : 0 ≤ q)
    (hα : 0 < α) (hα' : α < 1) (b : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ {κ : Type} [Fintype κ] [Nonempty κ]
      (A : PrefixArray m n (boundaryHorizon (T n)) κ), Diag.Aspect (Fin n) κ C →
      (∀ i, Diag.Hyp (4 ^ boundaryHorizon (T n)) C ((log n)^q) (A i)) →
      Prefix (4 ^ boundaryHorizon (T n)) A Fin.val →
      |(blocks (Fin m) n κ).real (ahead (lowerSplit α (T n)) (boundaryHorizon (T n))
          (b * √(m*T n)) (pure A)) - chance α b| < ε := by
  filter_upwards [matched_prefixes m hT ht hC hq (half_pos hε),
    lower_uniform.{0} hm hT hα hα' b (Nat.cast_nonneg m) hε] with n hn hu
  intro κ _ _ A h₁ h₂ h₃
  exact hu _ _ (hn A h₁ h₂ h₃).2

theorem pure_first (hm : 0 < m) (hT : Tendsto T atTop atTop)
    (ht : ∀ᶠ n in atTop, T n ≤ log n / 6) (hC : 1 ≤ C) (hq : 0 ≤ q)
    (hα : 0 < α) (hα' : α < 1) (b : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ {κ : Type} [Fintype κ] [Nonempty κ]
      (A : PrefixArray m n (boundaryHorizon (T n)) κ), Diag.Aspect (Fin n) κ C →
      (∀ i, Diag.Hyp (4 ^ boundaryHorizon (T n)) C ((log n)^q) (A i)) →
      Prefix (4 ^ boundaryHorizon (T n)) A Fin.val →
      |(blocks (Fin m) n κ).real {z | b * √(m*T n) <
          maximum 0 (lowerSplit α (T n)) (fun i => pure A i z)} -
          (Reflection.folded α.toNNReal).real (Set.Ioi b)| < ε := by
  filter_upwards [matched_prefixes m hT ht hC hq (half_pos hε),
    first_uniform.{0} hm hT hα hα' b (Nat.cast_nonneg m) hε] with n hn hu
  intro κ _ _ A h₁ h₂ h₃
  exact hu _ _ (hn A h₁ h₂ h₃).2

/-- Appendix J. Simultaneously for all smaller positive bin widths and larger
cutoffs, the probability omitted outside the covered interval is small. -/
theorem pure_tight (hm : 0 < m) (hT : Tendsto T atTop atTop)
    (ht : ∀ᶠ n in atTop, T n ≤ log n / 6) (hC : 1 ≤ C) (hq : 0 ≤ q)
    (hα : 0 < α) (hα' : α < 1) (hε : 0 < ε) :
    ∃ η₀ K₀ : ℝ, 0 < η₀ ∧ 4 * η₀ < K₀ ∧ ∀ᶠ n in atTop,
      ∀ {κ : Type} [Fintype κ] [Nonempty κ]
      (A : PrefixArray m n (boundaryHorizon (T n)) κ), Diag.Aspect (Fin n) κ C →
      (∀ i, Diag.Hyp (4 ^ boundaryHorizon (T n)) C ((log n)^q) (A i)) →
      Prefix (4 ^ boundaryHorizon (T n)) A Fin.val →
      ∀ η K : ℝ, η ≤ η₀ → K₀ ≤ K →
        (blocks (Fin m) n κ).real (outside (lowerSplit α (T n)) √(m*T n) η K (pure A)) < ε := by
  obtain ⟨η₀,K₀,hη,hK,h⟩ := tight_uniform.{0} hm hT hα hα' (Nat.cast_nonneg m) hε
  refine ⟨η₀,K₀,hη,hK,?_⟩
  filter_upwards [matched_prefixes m hT ht hC hq (by positivity : 0 < ε/8),h] with n hn hu
  intro κ _ _ A h₁ h₂ h₃
  exact hu _ _ (hn A h₁ h₂ h₃).2

end GraphClustering.SearchLimit
end
