module

public import UniformWalkKnownPosterior
public import UniformWalkDraw

/-! The known-parameter posterior, sampled at any prescribed precision,
and the corresponding centered weights. No fitting step is needed. -/

@[expose] public section
namespace GraphClustering.UniformWalk.Known

open Degree GraphSample Finset
open UniformDyadic (GraphSlot AuxSlot degreeExpr degreeExpr_safe degreeExpr_ops
  degreeCost selectExpr selectExpr_safe selectExpr_ops selectExpr_eval selectInput selectCost
  seed_point point_range meanExpr meanExpr_eval sumExpr_safe auxExpr auxExpr_eval
  auxExpr_ops auxExpr_safe auxInput natExpr_safe natExpr_eval)
variable {ℓ n j : ℕ} {η : Param ℓ} {δ R : ℝ}

structure Pre (ℓ n j : ℕ) where
  count : Fin n → NetEval.Expr (GraphSlot n)
  prob : Fin ℓ → NetEval.Expr (Slot ℓ)
  seed : Uniform.Expr (Fin (Path.Color.width ((n^j)^3)))
  pick : Fin ℓ → NetEval.Expr (Option (Fin ℓ))
  aux : NetEval.Expr (AuxSlot ℓ)
  avg : NetEval.Expr (AuxSlot ℓ)
  edge : NetEval.Expr (Fin 5)

def prepare (ℓ n j : ℕ) : Pre ℓ n j :=
  ⟨degreeExpr, fun i => select i (n^2+1), UniformBits.endpointExpr (n^j) id,
    selectExpr, auxExpr ℓ, meanExpr ℓ, UniformRaw.center n⟩

namespace Pre
variable (P : Pre ℓ n j) (η : Param ℓ) (r : Fin ℓ → ℝ) (g : Graph n) (z : Path.Raw.Words n j)
noncomputable section

def feed (v : Fin n) := input η r ((P.count v).eval (edges g))
def q (v : Fin n) := fun i => (P.prob i).eval (P.feed η r g v)
def u (v : Fin n) := P.seed.eval (fun i => Path.Color.bit (z v i))
def hot (v : Fin n) := fun i => (P.pick i).eval (selectInput (P.q η r g v) (P.u z v))
def prop (v : Fin n) := P.aux.eval (auxInput η (P.hot η r g z v))
def inputs (v w : Fin n) : Fin 5 → ℝ :=
  ![Path.bit (g (v,w)), Path.bit (g (w,v)), P.avg.eval (auxInput η 0),
    P.prop η r g z v, P.prop η r g z w]
def matrix : Path.Mat n := Matrix.of fun v w => P.edge.eval (P.inputs η r g z v w)

def Safe :=
  P.avg.safe (auxInput η 0) ∧
  ∀ v, (P.count v).safe (edges g) ∧ P.seed.safe (fun i => Path.Color.bit (z v i)) ∧
    P.aux.safe (auxInput η (P.hot η r g z v)) ∧
    (∀ i, (P.prob i).safe (P.feed η r g v) ∧
      (P.pick i).safe (selectInput (P.q η r g v) (P.u z v))) ∧
    ∀ w, P.edge.safe (P.inputs η r g z v w)

end

/-- Evaluate the degree once per vertex, then each of the posterior
coordinates. The posterior words are shared by every candidate. -/
def work :=
  (∑ v, (P.count v).ops) +
  n * ((∑ i, (P.prob i).ops) + P.seed.cost + (∑ i, (P.pick i).ops) +
    P.aux.ops + UniformBits.width ((n^j)^3)) + P.avg.ops + n*n*P.edge.ops

end Pre

theorem prepare_correct [NeZero ℓ] (hδ : 0 < δ) (hη : InBox δ R η) (hn : 0 < n)
    (g : Graph n) (z : Path.Raw.Words n j) :
    let P := prepare ℓ n j
    P.Safe η (fixed η) g z ∧
    P.matrix η (fixed η) g z = Path.centered (Path.Raw.data (fun _ => η) g z) := by
  intro P
  have hf (v : Fin n) : P.feed η (fixed η) g v = input η (fixed η) (degree g v) :=
    congrArg (input η (fixed η)) (degree_eval g v)
  have hq (v : Fin n) : P.q η (fixed η) g v = posterior η (degree g v) := by
    funext i
    rw [Pre.q,hf]
    exact select_eval η (degree_lt g v) i
  have hu (v : Fin n) : P.u z v = BitPosterior.point (z v) := seed_point _
  have hh (v : Fin n) :
      P.hot η (fixed η) g z v = Path.Color.hot (Path.Raw.drawBits η g z v) := by
    funext i
    rw [Pre.hot,hq,hu]
    exact selectExpr_eval (fun a => (posterior_pos hδ hη _ a).le)
      (posterior_sum hδ hη _) (point_range _) i
  have ha (v : Fin n) :
      P.prop η (fixed η) g z v = η.2 (Path.Raw.drawBits η g z v) / mean η := by
    rw [Pre.prop,hh]
    exact auxExpr_eval _ _
  refine ⟨⟨sumExpr_safe (fun _ => ⟨trivial,trivial⟩),?_⟩,?_⟩
  · intro v
    refine ⟨degreeExpr_safe _ _,UniformBits.endpointExpr_safe _ _ _,auxExpr_safe hδ hη _,
      fun i => ⟨select_safe hδ hη _ _ _,selectExpr_safe _ _⟩,?_⟩
    intro w
    exact ⟨⟨trivial,trivial⟩,⟨⟨trivial,trivial⟩,trivial⟩,
      natExpr_safe _ _,by rw [natExpr_eval]; positivity⟩
  ext v w
  simp only [Pre.matrix, Matrix.of_apply, Pre.inputs, ha]
  rw [show P.edge = UniformRaw.center n from rfl,UniformRaw.center_eval]
  simp only [show P.avg = meanExpr ℓ from rfl,meanExpr_eval]
  rfl

def preBound (ℓ j n : ℕ) :=
  n * degreeCost n +
  n * (ℓ * ((n^2+1)*step ℓ n + 1) + (7*(n^j)^3+6) + ℓ * selectCost ℓ +
    (8*ℓ+3) + (n^j)^3) + (ℓ*4+1) + n*n*(2*n+11)

theorem prepare_bound (ℓ j n : ℕ) : (prepare ℓ n j).work ≤ preBound ℓ j n := by
  have hd : (∑ v : Fin n, (degreeExpr v).ops) ≤ n * degreeCost n := by
    simpa using sum_le_sum (s := univ) fun v _ => degreeExpr_ops (n := n) v
  have hq : (∑ i : Fin ℓ, (select i (n^2+1)).ops) ≤ ℓ * ((n^2+1)*step ℓ n + 1) := by
    simpa using sum_le_sum (s := univ) fun i _ => select_cost (ℓ := ℓ) (n := n) i le_rfl
  have hs : (∑ i : Fin ℓ, (selectExpr i).ops) ≤ ℓ * selectCost ℓ := by
    simpa using sum_le_sum (s := univ) fun i _ => selectExpr_ops (ℓ := ℓ) i
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hd (Nat.mul_le_mul_left n
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hq
      (UniformBits.endpointExpr_cost (n^j) id)) hs) (auxExpr_ops ℓ))
      (UniformBits.width_le _)))) (UniformRaw.mean_ops ℓ))
    (Nat.mul_le_mul_left _ (UniformRaw.center_ops n).le)

end GraphClustering.UniformWalk.Known
