module

public import PathMainTermCoordinates
public import PathMainTermGeometric

/-! Appendix N, Step 5 of Lean Lemma 18. Uniform approximation of the
deterministic main terms in (46), allowing signed trial interactions and
bounded degree functions. The hypotheses on the finite-size errors are
separate from the calculation of those errors under the comparison law. -/

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
open Finset GraphClustering.Degree
namespace GraphClustering.Path

variable {ℓ n L : ℕ} {η : Param ℓ} {δ R H B C : ℝ} {e f : Candidate}

/-- Keep the injection factor for the j+2 vertices of each length-(j+1) path. -/
def mainTerm (η : Param ℓ) (e f : Candidate) (n L : ℕ) : ℝ :=
  diagonalTerm η e f +
    ∑ j ∈ range L, embeddingFraction n (j+2) * pathTerm η e f j

/-- Independent of the two candidates, the degree law, n and the cutoff. -/
def mainConstant (R H B C : ℝ) : ℝ :=
  C + (C + R * H^4) * lengthCost B + R * H^4 / (1-B)

theorem mainConstant_nonneg (hR : 0 ≤ R) (hB₀ : 0 ≤ B) (hB : B < 1) (hC : 0 ≤ C) :
    0 ≤ mainConstant R H B C :=
  add_nonneg (add_nonneg hC (mul_nonneg (add_nonneg hC (by positivity))
    (lengthCost_nonneg hB₀))) (div_nonneg (by positivity) (sub_nonneg.mpr hB.le))

variable [NeZero ℓ]

/-- Length j+1 admits an endpoint error of size C(j+2)B^(j+1)/n.
The embedding-fraction error is handled separately in the proof. -/
theorem mainTerm_approx (hδ : 0 < δ) (hη : InBox δ R η)
    (hB₀ : 0 ≤ B) (hB : B < 1) (he : MainControlled η H B e)
    (hf : MainControlled η H B f) (hn : 0 < n) (hcut : (n:ℝ)*B^(3*L) ≤ 1)
    (hC : 0 ≤ C) {D : ℝ} {p : ℕ → ℝ}
    (hD : |D - diagonalTerm η e f| ≤ C/n)
    (hp : ∀ j ∈ range L, |p j - embeddingFraction n (j+2) * pathTerm η e f j| ≤
      C * ((j:ℝ)+2) * B^(j+1) / n) :
    |D + (∑ j ∈ range L, p j) - ⟪vector η e, vector η f⟫| ≤
      mainConstant R H B C * scale n := by
  have hR := (hδ.le.trans (hη.rate 0)).trans (hη.rate_le 0)
  have hA : 0 ≤ R * H^4 := by positivity
  rw [vector_inner_expansion hδ hη hB he hf]
  exact (main_geometric_bound hn hA hB₀ hB hC (pathTerm_bound hδ hη he hf) hD hp).trans
    (geometric_bound_to_scale hn hA hB₀ hB hC hcut)

/-- With exact endpoint and diagonal laws no error hypotheses are needed. -/
theorem mainTerm_inner (hδ : 0 < δ) (hη : InBox δ R η)
    (hB₀ : 0 ≤ B) (hB : B < 1) (he : MainControlled η H B e)
    (hf : MainControlled η H B f) (hn : 0 < n) (hcut : (n:ℝ)*B^(3*L) ≤ 1) :
    |mainTerm η e f n L - ⟪vector η e, vector η f⟫| ≤
      mainConstant R H B 0 * scale n := by
  unfold mainTerm
  exact mainTerm_approx hδ hη hB₀ hB he hf hn hcut le_rfl (by simp) (by simp)

end GraphClustering.Path
end
