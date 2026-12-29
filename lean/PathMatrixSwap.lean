module

public import PathMatrixFit
public import PathSwapAverage

/-! Appendix N, Step 6. Integrate the same posterior draws that occur in
the Step 1 comparison. The selection uses the observed graph. -/

@[expose] public section
open Finset Real Filter
namespace GraphClustering.Path
open Degree
noncomputable section

variable {ℓ n : ℕ} {θ : Param ℓ} {δ R : ℝ}

/-- Conditional expectation over the auxiliary type indices. -/
def posteriorTest (θ : Param ℓ) (F : JointTest ℓ n) (x : Fin n → Label ℓ) (g : Graph n) :=
  ∑ h, (∏ i, posterior θ (Degree.degree g i) (h i)) * F x g h

/-- The graph-generating parameter is η. The posterior uses the data-dependent fit. -/
def fittedMass (η : Param ℓ) (τ : ℝ) (fit : Graph n → Param ℓ) : JointTest ℓ n :=
  fun x g h => weight η τ (x,g) * ∏ i, posterior (fit g) (Degree.degree g i) (h i)

theorem posteriorTest_bounds [NeZero ℓ] (hδ : 0 < δ) (hθ : InBox δ R θ)
    (F : JointTest ℓ n) (hF : ∀ x g h, F x g h ∈ Set.Icc (0 : ℝ) 1)
    (x : Fin n → Label ℓ) (g : Graph n) :
    posteriorTest θ F x g ∈ Set.Icc (0 : ℝ) 1 := by
  have hw (h : Fin n → Fin ℓ) : 0 ≤ ∏ i, posterior θ (Degree.degree g i) (h i) :=
    prod_nonneg fun i _ => (posterior_pos hδ hθ _ _).le
  refine ⟨sum_nonneg fun h _ => mul_nonneg (hw h) (hF x g h).1, ?_⟩
  rw [← product_total (w := fun i => posterior θ (Degree.degree g i))
    (fun i => posterior_sum hδ hθ _)]
  exact sum_le_sum fun h _ => mul_le_of_le_one_right (hw h) (hF x g h).2

theorem fitted_expect (η : Param ℓ) (τ : ℝ) (fit : Graph n → Param ℓ)
    (F : Param ℓ → JointTest ℓ n) :
    Expect (fittedMass η τ fit) (fun x g h => F (fit g) x g h) =
      law η τ (fun x g => posteriorTest (fit g) (F (fit g)) x g) := by
  simp only [Expect, fittedMass, law, edgeAvg, posteriorTest, weight, mul_sum, mul_assoc]

theorem fixed_expect (θ : Param ℓ) (τ : ℝ) (F : JointTest ℓ n) :
    law θ τ (posteriorTest θ F) = Expect (jointMass θ τ) F := by
  exact (fitted_expect θ τ (fun _ => θ) (fun _ => F)).symm

/-- Step 6 on the joint law of labels, graph and auxiliary indices.
For arbitrary common conditional loading laws, F may be the conditional
probability of the failure event given these finite variables. -/
theorem fitted_joint_failure_uniform [NeZero ℓ] {S : Set (Param ℓ)} (hδ : 0 < δ) (hR : δ ≤ R)
    (hbox : S.Nonempty) (hsub : ∀ θ ∈ S, InBox δ R θ) :
    ∃ (A : ℕ) (fit : ℕ → (Fin (2 * ℓ) → ℝ) → Param ℓ), 0 < A ∧
      (∀ n : ℕ, 0 < n → Measurable (fit n)) ∧
      ∀ (t M : ℝ), t < 1 → 0 < M → ∃ C H : ℝ, 0 < C ∧ 0 < H ∧
      ∀ᶠ n : ℕ in atTop, ∀ τ : ℝ, |τ| ≤ t → ∀ (η : Param ℓ), η ∈ S →
      ∀ (F : Param ℓ → JointTest ℓ n) (b : ℝ), 0 ≤ b →
      (∀ θ ∈ S, ∀ x g h, F θ x g h ∈ Set.Icc (0 : ℝ) 1) →
      (∀ θ ∈ S, paramDistance θ η ≤ C * √(log n / n) →
        Expect (jointMass θ τ) (F θ) ≤ b * (n : ℝ) ^ (-H)) →
      Expect (fittedMass η τ (fun g => fit n (histogram ℓ g)))
        (fun x g h => F (fit n (histogram ℓ g)) x g h) ≤
        (C + A * √b) * (n : ℝ) ^ (-M) := by
  obtain ⟨A, fit, hA, hmeas, hfit⟩ := fitted_failure_uniform hδ hR hbox hsub
  refine ⟨A, fit, hA, hmeas, fun t M ht hM => ?_⟩
  obtain ⟨C,H,hC,hH,hbound⟩ := hfit t M ht hM
  refine ⟨C,H,hC,hH,?_⟩
  filter_upwards [hbound] with n hn
  intro τ hτ η hη F b hb hF hfixed
  rw [fitted_expect]
  apply hn τ hτ η hη (fun θ => posteriorTest θ (F θ)) b hb
  · exact fun θ hθ => posteriorTest_bounds hδ (hsub _ hθ) _ (hF θ hθ)
  · intro θ hθ hd
    rw [fixed_expect]
    exact hfixed θ hθ hd

/-- Specialization to a fixed interaction. -/
theorem fitted_joint_failure [NeZero ℓ] {S : Set (Param ℓ)} (hδ : 0 < δ) (hR : δ ≤ R)
    (hbox : S.Nonempty) (hsub : ∀ θ ∈ S, InBox δ R θ) :
    ∃ (A : ℕ) (fit : ℕ → (Fin (2 * ℓ) → ℝ) → Param ℓ), 0 < A ∧
      (∀ n : ℕ, 0 < n → Measurable (fit n)) ∧
      ∀ (τ M : ℝ), |τ| < 1 → 0 < M → ∃ C H : ℝ, 0 < C ∧ 0 < H ∧
      ∀ᶠ n : ℕ in atTop, ∀ (η : Param ℓ), η ∈ S →
      ∀ (F : Param ℓ → JointTest ℓ n) (b : ℝ), 0 ≤ b →
      (∀ θ ∈ S, ∀ x g h, F θ x g h ∈ Set.Icc (0 : ℝ) 1) →
      (∀ θ ∈ S, paramDistance θ η ≤ C * √(log n / n) →
        Expect (jointMass θ τ) (F θ) ≤ b * (n : ℝ) ^ (-H)) →
      Expect (fittedMass η τ (fun g => fit n (histogram ℓ g)))
        (fun x g h => F (fit n (histogram ℓ g)) x g h) ≤
        (C + A * √b) * (n : ℝ) ^ (-M) := by
  obtain ⟨A,fit,hA,hmeas,hfit⟩ := fitted_joint_failure_uniform hδ hR hbox hsub
  refine ⟨A,fit,hA,hmeas,fun τ m ht hm => ?_⟩
  obtain ⟨C,H,hC,hH,hh⟩ := hfit |τ| m ht hm
  refine ⟨C,H,hC,hH,?_⟩
  filter_upwards [hh] with n h
  exact h τ le_rfl

end
end GraphClustering.Path

