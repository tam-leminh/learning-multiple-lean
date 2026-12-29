module

public import DegreeGraph

/-!
Appendix N, Lean Lemma 18, Step 1. Keep each sign fixed when exchanging
the graph-generating type with the auxiliary draw at each vertex.
-/

@[expose] public section
noncomputable section

namespace GraphClustering.Path
open GraphClustering.Degree

variable {ℓ n : ℕ}

def swapLabels (x : Fin n → Label ℓ) (h : Fin n → Fin ℓ) : Fin n → Label ℓ :=
  fun i => (h i, (x i).2)

/-- F evaluated with the rates yᵢ = D aᵢ. Lower triangle and diagonal
entries have zero edge rate and do not affect this product. -/
def swapFactor (η : Param ℓ) (τ : ℝ) (x : Fin n → Label ℓ) (g : Graph n) : ℝ :=
  Real.exp (∑ i, η.2 (x i).1) * ∏ e : Edge n, if g e then 1 else 1 - edgeRate η τ x e

theorem swapFactor_pos (η : Param ℓ) (τ : ℝ) (x : Fin n → Label ℓ) (g : Graph n)
    (he : ∀ e, edgeRate η τ x e < 1) : 0 < swapFactor η τ x g := by
  refine mul_pos (Real.exp_pos _) (Finset.prod_pos ?_)
  intro e _
  split
  · exact zero_lt_one
  · exact sub_pos.mpr (he e)

/-- Mass of a label vector, graph and auxiliary vector, in that order. -/
def jointMass (η : Param ℓ) (τ : ℝ) (x : Fin n → Label ℓ) (g : Graph n) (h : Fin n → Fin ℓ) : ℝ :=
  (∏ i, labelWeight η (x i)) * (∏ e, coin (edgeRate η τ x e) (g e)) *
    ∏ i, posterior η (degree g i) (h i)

/-- Under the comparison law, the auxiliary vector generates the graph. -/
def swappedMass (η : Param ℓ) (τ : ℝ) (x : Fin n → Label ℓ) (g : Graph n) (h : Fin n → Fin ℓ) : ℝ :=
  jointMass η τ (swapLabels x h) g (fun i => (x i).1)

end GraphClustering.Path
end
