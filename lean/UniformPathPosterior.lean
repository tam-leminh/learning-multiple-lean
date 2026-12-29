module

public import UniformDyadicCost
public import GraphBitLookup

/-! Endpoint posterior coordinates for the path matrix. The fit uses
the ordinary degree histogram. The endpoint degree counts a neighbor
exactly when one of the two oriented entries is set. This convention
also handles loops and repeated edges outside the model support. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
namespace GraphClustering.UniformDyadic

open NetEval Degree Finset
open GraphSample.BitPosterior (pathDegree pathDegree_le)
variable {n ℓ : ℕ} {δ R : ℝ} {η : Param ℓ}

def pathIncident (v j : Fin n) : Expr (GraphSlot n) :=
  let diff : Expr (GraphSlot n) := .sub (.var (.edge (v,j))) (.var (.edge (j,v)))
  .mul diff diff

def pathDegreeExpr (v : Fin n) : Expr (GraphSlot n) :=
  sumExpr n (pathIncident v)

def pathSlot (v : Fin n) : FitSlot ℓ → Expr (GraphSlot n)
  | .inl a => graphSlot v (.inl a : FitSlot ℓ)
  | .inr false => .var .base
  | .inr true => pathDegreeExpr v

theorem pathDegreeExpr_eval (δ R : ℝ) (g : Graph n) (v : Fin n) :
    (pathDegreeExpr v).eval (graphInput δ R g) = (pathDegree g v : ℝ) := by
  rw [pathDegreeExpr, sumExpr_eval, pathDegree, ← sum_boole]
  refine sum_congr rfl fun j _ => ?_
  cases h₁ : g (v,j) <;> cases h₂ : g (j,v) <;>
    norm_num [pathIncident, Expr.eval, graphInput, Path.bit, h₁, h₂]

theorem pathSlot_eval (δ R : ℝ) (g : Graph n) (v : Fin n) :
    (fun a : FitSlot ℓ => (pathSlot v a).eval (graphInput δ R g)) =
      fitInput (NetFit.scale δ R) (δ,R,histogram ℓ g) (pathDegree g v) := by
  funext a
  match a with
  | .inl .lower => rfl
  | .inl .upper => rfl
  | .inl (.freq k) => exact freqExpr_eval δ R g k.val
  | .inr false => rfl
  | .inr true => exact pathDegreeExpr_eval δ R g v

theorem pathSlot_safe (x : GraphSlot n → ℝ) (v : Fin n) (a : FitSlot ℓ) :
    (pathSlot v a).safe x := by
  match a with
  | .inl b => exact graphSlot_safe x v (.inl b : FitSlot ℓ)
  | .inr false => trivial
  | .inr true =>
    rw [pathSlot, pathDegreeExpr]
    exact sumExpr_safe fun _ => ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩

theorem pathDegreeExpr_ops (v : Fin n) : (pathDegreeExpr v).ops ≤ n * (7+1) + 1 :=
  sumExpr_ops (a := 7) (t := pathIncident v) fun _ => le_rfl

theorem pathSlot_ops (v : Fin n) (a : FitSlot ℓ) :
    (pathSlot v a).ops ≤ graphSlotCost ℓ n := by
  match a with
  | .inl b => exact graphSlot_ops v (.inl b : FitSlot ℓ)
  | .inr false => exact graphSlot_ops v (.inr false : FitSlot ℓ)
  | .inr true =>
    refine (pathDegreeExpr_ops v).trans ?_
    unfold graphSlotCost freqCost equalCost degreeCost
    ring_nf
    omega

variable [NeZero ℓ]

def pathPosterior {d : ℕ} (hd : 0 < d) (v : Fin n) (i : Fin ℓ) : Expr (GraphSlot n) :=
  (fitted hd n i).bind (pathSlot v)

theorem pathPosterior_ops {d : ℕ} (hd : 0 < d) (v : Fin n) (i : Fin ℓ) :
    (pathPosterior hd v i).ops ≤ graphCost d ℓ n :=
  (Expr.ops_bind (pathSlot_ops v) _).trans
    (Nat.mul_le_mul_right _ (fitted_ops hd (Nat.zero_lt_of_lt v.isLt) i))

theorem path_posterior (hδ : 0 < δ) (hR : δ ≤ R) (hη : InBox δ R η)
    (g : Graph n) (v : Fin n) (i : Fin ℓ) :
    let e := pathPosterior (NetFit.scale_pos δ R) v i
    let θ := UniformFit.fit δ R n (histogram ℓ g)
    e.eval (graphInput δ R g) = Degree.posterior θ (pathDegree g v) i ∧
      e.safe (graphInput δ R g) ∧ e.ops ≤ graphCost (NetFit.scale δ R) ℓ n := by
  have hn := Nat.zero_lt_of_lt v.isLt
  have hf := fitted_spec hδ hR hη hn (histogram ℓ g) (pathDegree_le g v) i
  refine ⟨?_, ?_, pathPosterior_ops _ v i⟩
  · rw [pathPosterior, Expr.eval_bind, pathSlot_eval]
    exact hf.1
  · rw [pathPosterior]
    apply Expr.safe_bind _ (pathSlot_safe _ _)
    rw [pathSlot_eval]
    exact hf.2.1

theorem pathPosterior_poly {d : ℕ} (hd : 0 < d) (hn : 0 < n) :
    (∑ v : Fin n, ∑ i : Fin ℓ, (pathPosterior hd v i).ops) ≤
      ℓ * graphCost d ℓ 1 * n^(2 * (2*ℓ-1) + 15) := by
  calc
    _ ≤ ∑ _v : Fin n, ∑ _i : Fin ℓ, graphCost d ℓ 1 * n^(2 * (2*ℓ-1) + 14) :=
      sum_le_sum fun v _ => sum_le_sum fun i _ =>
        (pathPosterior_ops hd v i).trans (graphCost_poly d ℓ hn)
    _ = _ := by
      rw [pow_succ n (2 * (2*ℓ-1) + 14)]
      simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      ring

end GraphClustering.UniformDyadic
