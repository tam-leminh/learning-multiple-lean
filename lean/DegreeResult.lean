module

public import DegreeRoots
public import DegreePosterior
public import DegreeHistogram
public import DegreeEstimation

/-! Appendix N, Lean Lemma 17. The grid search uses the maximum norm internally.
The reported estimation and continuity bounds use Euclidean distances. -/

@[expose] public section
noncomputable section
open Filter Finset
namespace GraphClustering.Degree

variable {ℓ : ℕ} {δ R : ℝ}

def paramDistance (η θ : Param ℓ) : ℝ :=
  Real.sqrt ((∑ i, (η.1 i - θ.1 i)^2) + ∑ i, (η.2 i - θ.2 i)^2)

theorem paramDistance_bounds (η θ : Param ℓ) :
    dist η θ ≤ paramDistance η θ ∧
      paramDistance η θ ≤ Real.sqrt (2 * ℓ) * dist η θ := by
  let d := dist η θ
  have hd : 0 ≤ d := dist_nonneg
  have hl : dist η.1 θ.1 ≤ d := by unfold d; rw [Prod.dist_eq]; exact le_max_left _ _
  have hr : dist η.2 θ.2 ≤ d := by unfold d; rw [Prod.dist_eq]; exact le_max_right _ _
  have control (x y : Fin ℓ → ℝ) (h : dist x y ≤ d) :
      ∑ i, (x i - y i)^2 ≤ (ℓ:ℝ)*d^2 := by
    calc
      _ ≤ ∑ _ : Fin ℓ, d^2 := by
        apply sum_le_sum
        intro i _
        have hi := (dist_pi_le_iff hd).mp h i
        rw [Real.dist_eq] at hi
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hi 2
      _ = _ := by simp
  unfold paramDistance
  constructor
  · rw [Prod.dist_eq, max_le_iff]
    constructor
    · apply (dist_pi_le_iff (Real.sqrt_nonneg _)).mpr
      intro i
      rw [Real.dist_eq]
      apply Real.le_sqrt_of_sq_le
      rw [sq_abs]
      exact (single_le_sum (f := fun j => (η.1 j - θ.1 j)^2)
        (fun _ _ => sq_nonneg _) (mem_univ i)).trans
          (le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _))
    · apply (dist_pi_le_iff (Real.sqrt_nonneg _)).mpr
      intro i
      rw [Real.dist_eq]
      apply Real.le_sqrt_of_sq_le
      rw [sq_abs]
      exact (single_le_sum (f := fun j => (η.2 j - θ.2 j)^2)
        (fun _ _ => sq_nonneg _) (mem_univ i)).trans
          (le_add_of_nonneg_left (sum_nonneg fun _ _ => sq_nonneg _))
  · rw [Real.sqrt_le_iff, mul_pow, Real.sq_sqrt (by positivity)]
    exact ⟨by positivity, (add_le_add (control _ _ hl) (control _ _ hr)).trans_eq
      (by unfold d; ring)⟩

/-- Lemma 17(ii), (32), including convergence of the two sums of squares.
The supremum is over all nonnegative degrees and all propensity types. -/
theorem degree_lipschitz [NeZero ℓ] (hδ : 0 < δ) (hR : δ ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ η θ : Param ℓ, InBox δ R η → InBox δ R θ →
      Summable (fun k => (√(mass η k) - √(mass θ k))^2) ∧
      Summable (fun k => (√(sizeMass η k) - √(sizeMass θ k))^2) ∧
      √(∑' k, (√(mass η k) - √(mass θ k))^2) +
      √(∑' k, (√(sizeMass η k) - √(sizeMass θ k))^2) +
      (⨆ j : ℕ × Fin ℓ, |posterior η j.1 j.2 - posterior θ j.1 j.2|) ≤
        C * paramDistance η θ := by
  obtain ⟨U, hU, hu⟩ := roots_lipschitz (ℓ := ℓ) hδ hR
  obtain ⟨V, hV, hv⟩ := posterior_lipschitz (ℓ := ℓ) hδ hR
  refine ⟨U+V, by positivity, fun η θ hη hθ => ?_⟩
  obtain ⟨h₁, h₂⟩ := roots_summable hδ hη hθ
  refine ⟨h₁, h₂, le_trans ?_
    (mul_le_mul_of_nonneg_left (paramDistance_bounds η θ).1 (by positivity))⟩
  rw [add_mul]
  exact add_le_add (hu η θ hη hθ) (ciSup_le fun j => hv η θ hη hθ j.1 j.2)

/-- Lemma 17(i), (31). S can be any nonempty enlarged parameter set.
The estimator sees only the first 2ℓ empirical degree frequencies.
The tail probability averages over the edges and all latent labels. -/
theorem degree_fit [NeZero ℓ] {S : Set (Param ℓ)}
    (hδ : 0 < δ) (hR : δ ≤ R) (hbox : S.Nonempty) (hsub : ∀ η ∈ S, InBox δ R η) :
    ∃ (A : ℕ) (fit : ℕ → (Fin (2 * ℓ) → ℝ) → Param ℓ), 0 < A ∧
      (∀ n : ℕ, 0 < n → Measurable (fit n) ∧ ∃ T : Finset (Param ℓ),
        T.card ≤ A * n ^ (2 * ℓ - 1) ∧
        (∀ θ ∈ T, θ ∈ S) ∧ (∀ z, fit n z ∈ T)) ∧
      ∀ M : ℝ, 0 < M → ∃ C : ℝ, 0 < C ∧
        ∀ᶠ n : ℕ in atTop, ∀ (η : Param ℓ) (τ : ℝ), η ∈ S → |τ| ≤ 1 →
          graphAvg (n := n) η τ (fun g =>
            if C * Real.sqrt (Real.log n / n) < paramDistance (fit n (histogram ℓ g)) η
            then 1 else 0) ≤ C * (n : ℝ) ^ (-M) := by
  obtain ⟨A, fit, hA, hgrid, hfit⟩ := degree_estimation_of_histogram hδ hR hbox hsub
    (histogram_concentration hδ hR)
  refine ⟨A, fit, hA, hgrid, fun M hM => ?_⟩
  obtain ⟨C, hC, htail⟩ := hfit M hM
  let D := max C (Real.sqrt (2 * ℓ) * C)
  have hCD : C ≤ D := le_max_left _ _
  refine ⟨D, hC.trans_le hCD, ?_⟩
  filter_upwards [htail, tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (2*R^2/δ))] with n h hn
  intro η τ hη ht
  refine le_trans ?_ ((h η τ hη ht).trans
    (mul_le_mul_of_nonneg_right hCD (Real.rpow_nonneg (Nat.cast_nonneg _) _)))
  apply graph_mono hδ (hsub _ hη) ht hn
  intro g
  split_ifs with hbad hlarge
  · exact le_rfl
  · exfalso
    apply (not_lt.mpr _) hbad
    refine (paramDistance_bounds _ _).2.trans ?_
    exact le_trans (mul_le_mul_of_nonneg_left (le_of_not_gt hlarge) (Real.sqrt_nonneg _))
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))
  · exact zero_le_one
  · exact le_rfl

end GraphClustering.Degree
end
