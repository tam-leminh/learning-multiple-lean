module

public import PathSwap
public import PathExpansionLog
public import DegreeAveragesLaw

/-! Appendix N, (40). A test can be the conditional probability of an
event given the labels, graph and posterior draws. This permits extra
variables with a common conditional distribution in both experiments. -/

@[expose] public section
noncomputable section

namespace GraphClustering.Path
open Degree Finset

variable {ℓ n : ℕ}

abbrev JointTest (ℓ n : ℕ) := (Fin n → Label ℓ) → Graph n → (Fin n → Fin ℓ) → ℝ

def Expect (μ F : JointTest ℓ n) : ℝ :=
  ∑ x, ∑ g, ∑ h, μ x g h * F x g h

theorem Expect_mono {μ F G : JointTest ℓ n} (hμ : ∀ x g h, 0 ≤ μ x g h)
    (hFG : ∀ x g h, F x g h ≤ G x g h) : Expect μ F ≤ Expect μ G :=
  sum_le_sum fun x _ => sum_le_sum fun g _ => sum_le_sum fun h _ =>
    mul_le_mul_of_nonneg_left (hFG x g h) (hμ x g h)

theorem Expect_add (μ F G : JointTest ℓ n) :
    Expect μ (fun x g h => F x g h + G x g h) = Expect μ F + Expect μ G := by
  simp only [Expect, mul_add, sum_add_distrib]

theorem Expect_const_mul (μ F : JointTest ℓ n) (c : ℝ) :
    Expect μ (fun x g h => c * F x g h) = c * Expect μ F := by
  simp only [Expect, mul_sum, mul_left_comm c]

variable {δ R τ : ℝ} {η : Param ℓ}

theorem Expect_joint [NeZero ℓ] (hδ : 0 < δ) (hη : InBox δ R η) (τ : ℝ)
    (F : (Fin n → Label ℓ) → Graph n → ℝ) :
    Expect (jointMass η τ) (fun x g _ => F x g) = jointAvg η τ F := by
  simp only [Expect, ← sum_mul, jointMass_marginal hδ hη, jointAvg, edgeAvg, mul_sum, mul_assoc]

/-- Integrate a conditional bound under the original law. -/
theorem Expect_conditional_le [NeZero ℓ] (hδ : 0 < δ) (hη : InBox δ R η)
    (ht : |τ| ≤ 1) (hn : 2 * R ^ 2 / δ ≤ n) {F : JointTest ℓ n} {c : ℝ}
    (hF : ∀ x g, ∑ h, (∏ i, posterior η (degree g i) (h i)) * F x g h ≤ c) :
    Expect (jointMass η τ) F ≤ c := by
  have hu : Expect (jointMass η τ) (fun _ _ _ => c : JointTest ℓ n) = c := by
    rw [Expect]
    simp only [← sum_mul, jointMass_total hδ hη, one_mul]
  refine le_trans ?_ hu.le
  refine sum_le_sum fun x _ => sum_le_sum fun g _ => ?_
  rw [← sum_mul, jointMass_marginal hδ hη]
  simp only [jointMass, mul_assoc, ← mul_sum]
  have hpos : 0 ≤ (∏ i, labelWeight η (x i)) * ∏ e, coin (edgeRate η τ x e) (g e) := by
    rw [← jointMass_marginal hδ hη]
    exact sum_nonneg fun h _ => jointMass_nonneg hδ hη ht hn x g h
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hF x g) hpos

instance squareControlDecidable (η : Param ℓ) (x : Fin n → Label ℓ) (B : ℝ) :
    Decidable (SquareControl η x B) := by
  unfold SquareControl
  infer_instance

end GraphClustering.Path
end
