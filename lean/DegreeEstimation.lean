module
public import DegreeFit
public import DegreeInverse
public import DegreeLaw
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Choose

/-! Lemma 17(i). The same finite-range degree estimator works for every
fixed polynomial error exponent. The only probabilistic input here is the
uniform concentration rate for the first 2ℓ degree frequencies. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section

namespace GraphClustering.Degree
open Filter

private theorem mesh_le_rate {n : ℕ} (hn : 0 < n) (he : Real.exp 1 ≤ n) :
    1 / (n : ℝ) ≤ Real.sqrt (Real.log n / n) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 1 ≤ Real.log n := (Real.le_log_iff_exp_le (by positivity)).mpr he
  apply Real.le_sqrt_of_sq_le
  rw [sq]
  exact (mul_le_of_le_one_right (by positivity) (div_le_one_of_le₀ hn' (by positivity))).trans
    (div_le_div_of_nonneg_right hlog (by positivity))

/-- Equation (31) follows from the histogram rate. The coefficient of the
range bound and the entire estimator sequence are chosen before M. -/
theorem degree_estimation_of_histogram {ℓ : ℕ} [NeZero ℓ] {δ R : ℝ} {S : Set (Param ℓ)}
    (hδ : 0 < δ) (hR : δ ≤ R) (hbox : S.Nonempty) (hsub : ∀ η ∈ S, InBox δ R η)
    (hhist : ∀ M : ℝ, 0 < M → ∃ C : ℝ, 0 < C ∧
      ∀ᶠ n : ℕ in atTop, ∀ (η : Param ℓ) (τ : ℝ), InBox δ R η → |τ| ≤ 1 →
        graphAvg (n := n) η τ (fun g =>
          if C * Real.sqrt (Real.log n / n) < dist (histogram ℓ g) (first η)
          then 1 else 0) ≤ C * (n : ℝ) ^ (-M)) :
    ∃ (A : ℕ) (fit : ℕ → (Fin (2 * ℓ) → ℝ) → Param ℓ), 0 < A ∧
      (∀ n : ℕ, 0 < n → Measurable (fit n) ∧ ∃ T : Finset (Param ℓ),
        T.card ≤ A * n ^ (2 * ℓ - 1) ∧
        (∀ θ ∈ T, θ ∈ S) ∧ (∀ z, fit n z ∈ T)) ∧
      ∀ M : ℝ, 0 < M → ∃ C : ℝ, 0 < C ∧
        ∀ᶠ n : ℕ in atTop, ∀ (η : Param ℓ) (τ : ℝ), η ∈ S → |τ| ≤ 1 →
          graphAvg (n := n) η τ (fun g =>
            if C * Real.sqrt (Real.log n / n) < dist (fit n (histogram ℓ g)) η
            then 1 else 0) ≤ C * (n : ℝ) ^ (-M) := by
  obtain ⟨L, hL, hinv⟩ := first_inverse_lipschitz (ℓ := ℓ) hδ hR
  obtain ⟨U, hU, hfwd⟩ := first_lipschitz (ℓ := ℓ) hδ hR
  obtain ⟨A, B, hB, hfit⟩ := exists_degree_fit hδ hR hbox hsub hL.le hU.le hinv hfwd
  choose! fit T hfit using hfit
  refine ⟨A + 1, fit, Nat.succ_pos _, ?_, ?_⟩
  · intro n hn
    obtain ⟨hm, hcard, hs, hf, _⟩ := hfit n hn
    refine ⟨hm, T n, hcard.trans ?_, hs, hf⟩
    exact Nat.mul_le_mul_right _ (Nat.le_succ _)
  intro M hM
  obtain ⟨C, hC, hhistC⟩ := hhist M hM
  let D := max C (B * (1 + C))
  have hCD : C ≤ D := le_max_left _ _
  refine ⟨D, hC.trans_le hCD, ?_⟩
  filter_upwards [hhistC, eventually_gt_atTop (0 : ℕ),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2 * R ^ 2 / δ)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (Real.exp 1))]
    with n hhistn hn hsize he
  intro η τ hη ht
  refine le_trans ?_ ((hhistn η τ (hsub η hη) ht).trans
    (mul_le_mul_of_nonneg_right hCD (Real.rpow_nonneg (Nat.cast_nonneg n) _)))
  apply graph_mono hδ (hsub η hη) ht hsize
  intro g
  let t := Real.sqrt (Real.log n / n)
  by_cases hbad : C * t < dist (histogram ℓ g) (first η)
  · rw [ite_eq_left hbad]
    split <;> norm_num
  · have hgood : dist (fit n (histogram ℓ g)) η ≤ D * t := by
      calc
        _ ≤ B * (1 / n + dist (histogram ℓ g) (first η)) :=
          (hfit n hn).2.2.2.2 _ η hη
        _ ≤ B * (t + C * t) := mul_le_mul_of_nonneg_left
          (add_le_add (mesh_le_rate hn he) (le_of_not_gt hbad)) hB.le
        _ = B * (1 + C) * t := by ring
        _ ≤ D * t := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)
    rw [ite_eq_right (not_lt.mpr hgood), ite_eq_right hbad]

end GraphClustering.Degree
