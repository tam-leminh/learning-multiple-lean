module

public import DegreeResult

/-! Extend the uniform asymptotic bound in Lemma 17(i) to every positive
network size for which all conditional edge probabilities are valid. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section

namespace GraphClustering.Degree

open Filter Finset

variable {ℓ n : ℕ} {δ R : ℝ}

private theorem valid_mono {η : Param ℓ} {τ : ℝ}
    (hδ : 0 < δ) (hη : InBox δ R η) (ht : |τ| ≤ 1)
    (hvalid : ∀ x : Fin n → Label ℓ, ∀ e, edgeRate η τ x e ≤ 1)
    {F G : Graph n → ℝ} (h : ∀ g, F g ≤ G g) :
    graphAvg η τ F ≤ graphAvg η τ G := by
  apply sum_le_sum
  intro x _
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun i _ =>
    div_nonneg (hδ.le.trans (hη.weight _)) (by norm_num))
  apply sum_le_sum
  intro g _
  refine mul_le_mul_of_nonneg_left (h g) (prod_nonneg ?_)
  intro e _
  unfold coin
  split
  · exact (rate_bounds hδ hη ht x e).1
  · exact sub_nonneg.mpr (hvalid x e)

/-- Lemma 17(i), (31), for every valid positive size. The estimator and
its finite range are independent of the desired failure exponent. -/
theorem degree_fit_all [NeZero ℓ] {S : Set (Param ℓ)}
    (hδ : 0 < δ) (hR : δ ≤ R) (hbox : S.Nonempty) (hsub : ∀ η ∈ S, InBox δ R η) :
    ∃ (A : ℕ) (fit : ℕ → (Fin (2 * ℓ) → ℝ) → Param ℓ), 0 < A ∧
      (∀ n : ℕ, 0 < n → Measurable (fit n) ∧ ∃ T : Finset (Param ℓ),
        T.card ≤ A * n ^ (2 * ℓ - 1) ∧
        (∀ θ ∈ T, θ ∈ S) ∧ (∀ z, fit n z ∈ T)) ∧
      ∀ M : ℝ, 0 < M → ∃ C : ℝ, 0 < C ∧
        ∀ n : ℕ, 0 < n → ∀ (η : Param ℓ) (τ : ℝ), η ∈ S → |τ| ≤ 1 →
          (∀ x : Fin n → Label ℓ, ∀ e, edgeRate η τ x e ≤ 1) →
          graphAvg (n := n) η τ (fun g =>
            if C * Real.sqrt (Real.log n / n) < paramDistance (fit n (histogram ℓ g)) η
            then 1 else 0) ≤ C * (n : ℝ) ^ (-M) := by
  obtain ⟨A, fit, hA, hgrid, hfit⟩ := degree_fit hδ hR hbox hsub
  refine ⟨A, fit, hA, hgrid, fun M hM => ?_⟩
  obtain ⟨C, hC, htail⟩ := hfit M hM
  obtain ⟨N, hN⟩ := eventually_atTop.mp htail
  let D := max C ((N : ℝ) ^ M)
  have hCD : C ≤ D := le_max_left _ _
  refine ⟨D, hC.trans_le hCD, ?_⟩
  intro n hn η τ hη ht hvalid
  have hboxη := hsub η hη
  by_cases hlarge : N ≤ n
  · refine le_trans ?_ ((hN n hlarge η τ hη ht).trans
      (mul_le_mul_of_nonneg_right hCD (Real.rpow_nonneg (Nat.cast_nonneg _) _)))
    apply valid_mono hδ hboxη ht hvalid
    intro g
    split_ifs with hbad hbad'
    · exact le_rfl
    · exact (hbad' ((mul_le_mul_of_nonneg_right hCD (Real.sqrt_nonneg _)).trans_lt hbad)).elim
    · exact zero_le_one
    · exact le_rfl
  · refine le_trans ?_ (show 1 ≤ D * (n : ℝ) ^ (-M) from ?_)
    · refine le_trans ?_ (graph_total (n := n) hboxη τ).le
      apply valid_mono hδ hboxη ht hvalid
      intro g
      split <;> norm_num
    · rw [Real.rpow_neg (Nat.cast_nonneg n), ← div_eq_mul_inv, one_le_div (by positivity)]
      exact (Real.rpow_le_rpow (Nat.cast_nonneg n)
        (show (n : ℝ) ≤ N by exact_mod_cast (le_of_not_ge hlarge)) hM.le).trans (le_max_right _ _)

end GraphClustering.Degree
