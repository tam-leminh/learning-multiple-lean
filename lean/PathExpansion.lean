module

public import PathExpansionEvent
public import PathSwapAux

/-! Appendix N, equation (40), with a uniform polynomial exponent. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
namespace GraphClustering.Path
open Degree

variable {ℓ : ℕ} [NeZero ℓ] {δ R M : ℝ}

/-- The swap comparison for every test taking values in [0,1]. -/
theorem swap_transfer (hδ : 0 < δ) (hR : δ ≤ R) (hM : 0 < M) :
    ∃ k : ℝ, 0 < k ∧ ∀ᶠ n : ℕ in atTop, ∀ (η : Param ℓ) (τ : ℝ),
      InBox δ R η → |τ| ≤ 1 → ∀ F : JointTest ℓ n,
      (∀ x g h, F x g h ∈ Set.Icc (0:ℝ) 1) →
        Expect (jointMass η τ) F ≤ 17 * (n:ℝ)^(-M) +
          (n:ℝ)^k * Expect (swappedMass η τ) F :=
  swap_transfer_of_auxiliary hδ hR hM (auxiliary_control hδ hR M hM)

/-- Equation (40) on arbitrary event spaces, after drawing loadings and
other variables with the same conditional laws given the finite inputs.
The two experiments are probability measures. -/
theorem swap_event (hδ : 0 < δ) (hR : δ ≤ R) (hM : 0 < M) :
    ∃ k : ℝ, 0 < k ∧ ∀ᶠ n : ℕ in atTop, ∀ (η : Param ℓ) (τ : ℝ),
      InBox δ R η → |τ| ≤ 1 →
      ∀ (Ω : Type*) [MeasurableSpace Ω] (Q : Conditional ℓ n Ω),
      (∀ x g h, IsProbabilityMeasure (Q x g h)) →
      IsProbabilityMeasure (experiment (jointMass η τ) Q) ∧
      IsProbabilityMeasure (experiment (swappedMass η τ) Q) ∧
      ∀ E : Set Ω, (experiment (jointMass η τ) Q).real E ≤ 17 * (n:ℝ)^(-M) +
        (n:ℝ)^k * (experiment (swappedMass η τ) Q).real E := by
  obtain ⟨k, hk, hu⟩ := swap_transfer (ℓ := ℓ) hδ hR hM
  refine ⟨k, hk, ?_⟩
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hu, ht.eventually (eventually_ge_atTop (2*R^2/δ))] with n hn hc
  intro η τ hη hτ Ω m Q hQ
  have hp := jointMass_nonneg (n := n) hδ hη hτ hc
  have hq (x : Fin n → Label ℓ) g h : 0 ≤ swappedMass η τ x g h := hp _ _ _
  exact ⟨experiment_probability hp (jointMass_total hδ hη τ) Q,
    experiment_probability hq (swappedMass_total hδ hη τ) Q,
    experiment_comparison hp hq (hn η τ hη hτ) Q⟩

end GraphClustering.Path
end
