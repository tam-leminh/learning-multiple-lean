module

public import PathTreeTermLength
public import PathTreeSignLaw

/-! Appendix N, Step 5. Sum the actual tree terms over all placements,
vertex types, signs and path flags. Both the open signed path and the
matched path in the trace are covered. -/

@[expose] public section
noncomputable section
open Finset GraphClustering.Degree GraphClustering.LocalLaw
open scoped Classical RealInnerProductSpace
namespace GraphClustering.Path.Tree
open Endpoint

variable {ℓ n j L : ℕ} [NeZero ℓ] {η : Param ℓ} {δ R H B τ C D : ℝ} {e f : Candidate}

/-- Each pinned expectation uses the joint graph law, with the actual
degrees. The sum over flags includes paths with absent edges. -/
def treeLength (η : Param ℓ) (e f : Candidate) (n : ℕ) (τ : ℝ) (trace : Bool) (j : ℕ) : ℝ :=
  (∑ u : Fin (j+2) ↪ Fin n, ∑ x : Fin (j+2) → Fin ℓ,
    gain trace e f ^ (j+1) *
      ∑ z : Signs (j+1), ∑ b : Flags (j+1), centeredProduct trace (baseProb n η x) z b *
        pinned η τ (line (j+1)) b (fun i => (x i,z i)) u 0 (Fin.last (j+1)) (ends e f)) / n

theorem treeLength_eq (hδ : 0 < δ) (hη : InBox δ R η) (hn : cap δ R ≤ n)
    (e f : Candidate) (τ : ℝ) (trace : Bool) (j : ℕ) :
    treeLength η e f n τ trace j = lengthTerm η e f n τ trace j := by
  have hn' := (cap_pos hδ hη).trans_le hn
  have h (x : Fin (j+2) → Fin ℓ) :
      labelPathWeight η j x = (∏ i, η.1 (x i)) * (∏ a, edgeP η n x a) * (n:ℝ)^(j+1) := by
    rw [slot_product, labelPathWeight]
    simp only [edgeP, pathSlot, prod_div_distrib, prod_const, card_univ, Fintype.card_fin]
    field_simp
  unfold treeLength
  simp only [actual_average]
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_embedding_eq,Fintype.card_fin,
    Fintype.card_fin,lengthTerm,embeddingFraction,mul_sum,sum_div,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [h,edgeValue,pow_succ (n:ℝ) (j+1)]
  have hp : 0 < ∏ a, edgeP η n x a := prod_pos fun a _ => (edgeP_range hδ hη hn x a).1
  change _ * (_ * (_ * avg trace (edgeP η n x) τ (actual η e f n τ x))) / n = _
  field_simp

/-- A uniform lower bound on the replacement interaction costs at
most the available geometric ratio. -/
theorem replacement (hδ : 0 < δ) (hη : InBox δ R η) (hB : 0 < B) (hB₁ : B < 1) :
    0 < B / (1+R) ∧ B / (1+R) ≤ 1 ∧ cg η * (B / (1+R))^2 ≤ B := by
  have hR : 0 ≤ R := (hδ.le.trans (hη.rate 0)).trans (hη.rate_le _)
  have hc : cg η ≤ R := by
    rw [cg, div_le_iff₀ (mean_pos hδ hη),mean,mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [sq,mul_left_comm R]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hη.rate_le i) (hδ.le.trans (hη.rate i)))
      (hδ.le.trans (hη.weight i))
  have hq : B / (1+R) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  refine ⟨by positivity,hq,?_⟩
  calc
    _ ≤ (1+R) * (B / (1+R)) := mul_le_mul (by linarith) (by
      rw [sq]; exact mul_le_of_le_one_right (by positivity) hq) (sq_nonneg _) (by positivity)
    _ = _ := by field_simp

def treeCost (δ R H B C : ℝ) :=
  C + (lossCost δ R H (B/(1+R)) + tiltCost δ R H)

/-- The deterministic tree contribution to (46). The only additional
approximation required here is for the diagonal term. For the open path
the second interaction is the generating one. For the trace both
interactions may be arbitrary admissible trial values. -/
theorem tree_approx (hδ : 0 < δ) (hη : InBox δ R η)
    (hB : 0 < B) (hB₁ : B < 1) (he : MainControlled η H B e) (hf : MainControlled η H B f)
    (ht : |τ| ≤ 1) (hn : cap δ R ≤ n) (hL : L+1 ≤ n)
    (hcut : (n:ℝ)*B^(3*L) ≤ 1) (trace : Bool) (hτ : trace = false → f.t = τ)
    (hC : 0 ≤ C) (hD : |D - diagonalTerm η e f| ≤ C/n) :
    |D + (∑ j ∈ range L, treeLength η e f n τ trace j) - ⟪vector η e, vector η f⟫| ≤
      mainConstant R H B (treeCost δ R H B C) * scale n := by
  obtain ⟨hq,hq₁,hqB⟩ := replacement hδ hη hB hB₁
  have hc := cap_pos hδ hη
  have hx : 0 ≤ lossCost δ R H (B/(1+R)) + tiltCost δ R H :=
    add_nonneg (lossCost_nonneg hδ hη) (by unfold tiltCost; positivity)
  refine mainTerm_approx hδ hη hB.le hB₁ he hf (by omega) hcut (add_nonneg hC hx)
    (hD.trans (div_le_div_of_nonneg_right (le_add_of_nonneg_right hx) (Nat.cast_nonneg _))) ?_
  intro j hj
  rw [treeLength_eq hδ hη hn]
  have hj' := mem_range.mp hj
  refine (length_error hδ hη he hf ht hn (by omega) trace hτ hq hq₁ hqB).trans ?_
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC) (by positivity))
      (by positivity)) (Nat.cast_nonneg _)

end GraphClustering.Path.Tree
end

