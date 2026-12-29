module

public import PathWalkLoadingDefs
public import PathWalkTarget
public import Mathlib.MeasureTheory.Integral.Pi

/-! Integrating under the comparison law. Reindex the two type vectors
before conditioning on the graph. The remaining types are independent
posterior draws and determine the loading laws. -/

@[expose] public section
noncomputable section
namespace GraphClustering.Path.Walk
open Finset MeasureTheory Degree PairTest
open scoped Classical

variable {ℓ n : ℕ} {η : Param ℓ} {δ R τ : ℝ}
  {Q : Fin ℓ → Measure ℝ} {F : Vertex n ℓ → ℝ}

def posteriorMean (η : Param ℓ) (Q : Fin ℓ → Measure ℝ) (F : Vertex n ℓ → ℝ)
    (x : Fin n → Label ℓ) (g : Graph n) : ℝ :=
  ∑ h : Fin n → Fin ℓ, (∏ i, posterior η (Degree.degree g i) (h i)) *
    ∫ b, F ((swapLabels x h,g,fun i => (x i).1),b) ∂loadingLaw Q (swapLabels x h)

theorem comparison_integrable (hm : Measurable F)
    (hi : ∀ x g h, Integrable (fun b => F ((x,g,h),b)) (loadingLaw Q x)) :
    Integrable F (Basis.comparison n η τ Q) := by
  unfold Basis.comparison experiment Basis.conditional
  refine integrable_finsetSum_measure.mpr fun x _ =>
    integrable_finsetSum_measure.mpr fun g _ =>
    integrable_finsetSum_measure.mpr fun h _ => ?_
  apply Integrable.smul_measure _ ENNReal.ofReal_ne_top
  exact (integrable_map_measure hm.aestronglyMeasurable (by fun_prop)).mpr (hi x g h)

private theorem swap_integral (η : Param ℓ) (τ : ℝ) (Q : Fin ℓ → Measure ℝ)
    (F : Vertex n ℓ → ℝ) (g : Graph n) :
    (∑ x, ∑ h, swappedMass η τ x g h * ∫ b, F ((x,g,h),b) ∂loadingLaw Q x) =
    ∑ x, (∏ i, labelWeight η (x i)) *
      ((∏ e, coin (edgeRate η τ x e) (g e)) * posteriorMean η Q F x g) := by
  let e : Equiv.Perm ((Fin n → Label ℓ) × (Fin n → Fin ℓ)) :=
    { toFun := fun p => (swapLabels p.1 p.2, fun i => (p.1 i).1)
      invFun := fun p => (swapLabels p.1 p.2, fun i => (p.1 i).1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simp only [posteriorMean, mul_sum, ← mul_assoc]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  exact Equiv.sum_comp e (fun p => jointMass η τ p.1 g p.2 *
    ∫ b, F ((swapLabels p.1 p.2,g,fun i => (p.1 i).1),b) ∂loadingLaw Q (swapLabels p.1 p.2))

theorem integral_comparison [NeZero ℓ] (hδ : 0 < δ) (hη : InBox δ R η)
    (ht : |τ| ≤ 1) (hn : 2*R^2/δ ≤ n)
    (hm : Measurable F) (hi : Integrable F (Basis.comparison n η τ Q)) :
    (∫ v, F v ∂Basis.comparison n η τ Q) = jointAvg η τ (posteriorMean η Q F) := by
  unfold Basis.comparison experiment Basis.conditional at hi ⊢
  trans ∑ x, ∑ g, ∑ h, swappedMass η τ x g h * ∫ b, F ((x,g,h),b) ∂loadingLaw Q x
  · rw [integral_finsetSum_measure (integrable_finsetSum_measure.mp hi)]
    refine sum_congr rfl fun x hx => ?_
    have hi' := integrable_finsetSum_measure.mp hi x hx
    rw [integral_finsetSum_measure (integrable_finsetSum_measure.mp hi')]
    refine sum_congr rfl fun g hg => ?_
    have hi'' := integrable_finsetSum_measure.mp hi' g hg
    rw [integral_finsetSum_measure (integrable_finsetSum_measure.mp hi'')]
    refine sum_congr rfl fun h _ => ?_
    have hμ : 0 ≤ swappedMass η τ x g h := jointMass_nonneg hδ hη ht hn _ _ _
    rw [integral_smul_measure, ENNReal.toReal_ofReal hμ, smul_eq_mul,
      integral_map (by fun_prop) hm.aestronglyMeasurable]
  · rw [sum_comm]
    simp only [swap_integral]
    rw [sum_comm]
    simp only [jointAvg, edgeAvg, mul_sum]

end GraphClustering.Path.Walk
end
