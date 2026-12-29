module

public import UniformRateBase
public import UniformRateCode

/-! Reuse the count and sampling program at the arithmetically
approximated rate values. The probability and draw are the ones defined
for the experiment with variable rates. -/

@[expose] public section
namespace GraphClustering.UniformWalk.Rate

open Degree GraphSample NetEval
open UniformDyadic (degreeExpr_safe selectExpr_safe selectExpr_eval
  seed_point point_range meanExpr meanExpr_eval sumExpr_safe sumExpr_eval auxExpr_eval
  auxExpr_safe natExpr_safe natExpr_eval power_eval fac_eval)
variable {ℓ n j k : ℕ} {η : Param ℓ} {δ R : ℝ}

theorem weight_eval (n j : ℕ) (η : Param ℓ) (y : ℝ) (k : ℕ) (i : Fin ℓ) :
    (Known.weight k i).eval (Known.input η (values n j η) y) =
      η.1 i * approxPhi n j (η.2 i) k := by
  simp only [Known.weight,Expr.eval,power_eval,fac_eval]
  rfl

theorem row_eval (n j : ℕ) (η : Param ℓ) (y : ℝ) (k : ℕ) (i : Fin ℓ) :
    (Known.row k i).eval (Known.input η (values n j η) y) = row n j η k i := by
  simp only [Known.row,Expr.eval,sumExpr_eval,weight_eval]
  rfl

theorem select_eval (n j : ℕ) (η : Param ℓ) {m : ℕ} (hk : k < m) (i : Fin ℓ) :
    (Known.select i m).eval (Known.input η (values n j η) k) = row n j η k i := by
  induction m with
  | zero => omega
  | succ l ih =>
    have ht : (Expr.var .count).eval (Known.input η (values n j η) k) = (k : ℝ) := rfl
    rw [Known.select, Expr.eval, natExpr_eval, ht]
    simp only [Nat.cast_le]
    split
    · obtain rfl : l = k := by omega
      exact row_eval n j η _ _ _
    · exact ih (by omega)

theorem select_safe [NeZero ℓ] (hδ : 0 < δ) (hη : InBox δ R η)
    (hR : R < (n:ℝ)) (hj : 0 < j) (y : ℝ) (m : ℕ) (i : Fin ℓ) :
    (Known.select i m).safe (Known.input η (values n j η) y) := by
  induction m with
  | zero => trivial
  | succ l ih =>
    refine ⟨natExpr_safe _ _,trivial,
      ⟨Known.weight_safe _ _ _,sumExpr_safe (Known.weight_safe _ _),?_⟩,ih⟩
    simp only [sumExpr_eval,weight_eval]
    exact (approxMass_bounds hδ hη hR hj l).1

theorem prepare_correct [NeZero ℓ] (hδ : 0 < δ) (hη : InBox δ R η) (hn : 0 < n)
    (hR : R < (n:ℝ)) (hj : 0 < j)
    (g : Graph n) (z : Path.Raw.Words n j) :
    let P := Known.prepare ℓ n j
    P.Safe η (values n j η) g z ∧
    P.matrix η (values n j η) g z = Path.centered (Path.fromGraph η g (draw η g z)) := by
  intro P
  have hf (v : Fin n) : P.feed η (values n j η) g v = Known.input η (values n j η) (degree g v) :=
    congrArg (Known.input η (values n j η)) (Known.degree_eval g v)
  have hq (v : Fin n) : P.q η (values n j η) g v = row n j η (degree g v) := by
    funext i
    rw [Known.Pre.q,hf]
    exact select_eval n j η (Known.degree_lt g v) i
  have hu (v : Fin n) : P.u z v = BitPosterior.point (z v) := seed_point _
  have hh (v : Fin n) :
      P.hot η (values n j η) g z v = Path.Color.hot (draw η g z v) := by
    funext i
    rw [Known.Pre.hot,hq,hu]
    exact selectExpr_eval (fun a => (row_pos hδ hη hR hj _ a).le)
      (row_sum hδ hη hR hj _) (point_range _) i
  have ha (v : Fin n) :
      P.prop η (values n j η) g z v = η.2 (draw η g z v) / mean η := by
    rw [Known.Pre.prop,hh]
    exact auxExpr_eval _ _
  refine ⟨⟨sumExpr_safe (fun _ => ⟨trivial,trivial⟩),?_⟩,?_⟩
  · intro v
    refine ⟨degreeExpr_safe _ _,UniformBits.endpointExpr_safe _ _ _,auxExpr_safe hδ hη _,
      fun i => ⟨select_safe hδ hη hR hj _ _ _,selectExpr_safe _ _⟩,?_⟩
    intro w
    exact ⟨⟨trivial,trivial⟩,⟨⟨trivial,trivial⟩,trivial⟩,
      natExpr_safe _ _,by rw [natExpr_eval]; positivity⟩
  ext v w
  simp only [Known.Pre.matrix, Matrix.of_apply, Known.Pre.inputs, ha]
  rw [show P.edge = UniformRaw.center n from rfl,UniformRaw.center_eval]
  simp only [show P.avg = meanExpr ℓ from rfl,meanExpr_eval]
  rfl

end GraphClustering.UniformWalk.Rate
