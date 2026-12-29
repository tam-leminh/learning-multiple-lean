module

public import PathWalkTreePin
public import PathWalkTreeSeg

/-! The exact leading contribution to the first moments in (46).
The two alternatives are the signed quadratic form and the trace
matched along the same unoriented path. -/

@[expose] public section
noncomputable section
open Finset GraphClustering.Degree GraphClustering.LocalLaw
open scoped Classical RealInnerProductSpace
namespace GraphClustering.Path.Tree
open Endpoint

variable {n ℓ j : ℕ}

theorem treePiece_joint (η : Param ℓ) (e f : Candidate) (τ : ℝ) (trace : Bool)
    (u : Fin (j+2) ↪ Fin n) :
    jointAvg η τ (fun x g => treePiece η e f trace x g u) =
      ∑ a : Fin (j+2) → Fin ℓ, gain trace e f ^ (j+1) *
        ∑ z : Signs (j+1), ∑ b : Flags (j+1),
          centeredProduct trace (baseProb n η a) z b *
            pinned η τ (line (j+1)) b (fun i => (a i,z i)) u 0 (Fin.last (j+1)) (ends e f) := by
  rw [← mul_sum,unpin_graph η τ (line (j+1)) u 0 (Fin.last (j+1))
    (fun a => centeredProduct trace (baseProb n η a)),joint_mul]
  refine joint_congr fun x g hg => ?_
  simp only [treePiece,centeredProduct,flag_product η x g hg u,mul_assoc]

theorem treeLength_joint (η : Param ℓ) (e f : Candidate) (n : ℕ) (τ : ℝ)
    (trace : Bool) (j : ℕ) :
    jointAvg η τ (fun x g => (∑ u : Fin (j+2) ↪ Fin n, treePiece η e f trace x g u) / n) =
      treeLength η e f n τ trace j := by
  rw [← joint_div,← joint_sum, treeLength]
  exact congrArg (· / (n:ℝ)) (sum_congr rfl fun u _ => treePiece_joint η e f τ trace u)

/-- Sum over all injective placements and use the weighted law of the
actual graph degrees. No comparison or approximation hypotheses are used. -/
theorem treeObservable_joint (η : Param ℓ) (e f : Candidate) (n : ℕ) (τ : ℝ)
    (L : ℕ) (trace : Bool) :
    jointAvg (n := n) η τ (treeObservable η e f L trace) =
      treeDiagonal η e f n τ + ∑ j ∈ range L, treeLength η e f n τ trace j := by
  simp only [← treeLength_joint, joint_sum,joint_add,treeDiagonal,degreeAverage,
    Bool.false_eq_true,ite_false,one_mul]
  refine joint_congr fun x g _ => ?_
  simp only [treeObservable, add_div, sum_div]

theorem treeObservable_mean [NeZero ℓ] {η : Param ℓ} {δ R H B τ : ℝ} {e f : Candidate} {L : ℕ}
    (hδ : 0 < δ) (hη : InBox δ R η)
    (hB : 0 < B) (hB₁ : B < 1) (he : MainControlled η H B e) (hf : MainControlled η H B f)
    (ht : |τ| ≤ 1) (hn : cap δ R ≤ n) (hL : L+1 ≤ n)
    (hcut : (n:ℝ)*B^(3*L) ≤ 1) (trace : Bool) (hτ : trace = false → f.t = τ) :
    |jointAvg (n := n) η τ (treeObservable η e f L trace) - ⟪vector η e, vector η f⟫| ≤
      mainConstant R H B (treeCost δ R H B (diagonalCost R H)) * scale n := by
  rw [treeObservable_joint]
  exact tree_contribution hδ hη hB hB₁ he hf ht hn hL hcut trace hτ

end GraphClustering.Path.Tree
end

