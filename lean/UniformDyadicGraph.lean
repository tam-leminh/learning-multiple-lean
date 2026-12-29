module

public import UniformDyadicFit

/-! The degree and histogram part of the uniform graph generator.
Apart from graph entries the only input values are the fixed class
bounds and one exponential fixed by their scale. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
namespace GraphClustering.UniformDyadic

open NetEval Degree
variable {n ℓ : ℕ} {δ R : ℝ} {η : Param ℓ}

inductive GraphSlot (n : ℕ) where
  | lower
  | upper
  | base
  | edge (e : Edge n)
  deriving DecidableEq

noncomputable def graphInput (δ R : ℝ) (g : Graph n) : GraphSlot n → ℝ
  | .lower => δ
  | .upper => R
  | .base => Real.exp (-1 / (NetFit.scale δ R : ℝ))
  | .edge e => if g e then 1 else 0

def incident (v a b : Fin n) : Expr (GraphSlot n) :=
  if a = v ∨ b = v then .var (.edge (a,b)) else .zero

def degreeExpr (v : Fin n) : Expr (GraphSlot n) :=
  sumExpr n (fun a => sumExpr n (incident v a))

def equalExpr (v : Fin n) (k : ℕ) : Expr (GraphSlot n) :=
  .branch (degreeExpr v) (natExpr k) (.branch (natExpr k) (degreeExpr v) .one .zero) .zero

def freqExpr (n k : ℕ) : Expr (GraphSlot n) :=
  .div (sumExpr n (fun i => equalExpr i k)) (natExpr n)

def graphSlot (v : Fin n) : FitSlot ℓ → Expr (GraphSlot n)
  | .inl .lower => .var .lower
  | .inl .upper => .var .upper
  | .inl (.freq k) => freqExpr n k.val
  | .inr false => .var .base
  | .inr true => degreeExpr v

theorem degreeExpr_eval (δ R : ℝ) (g : Graph n) (v : Fin n) :
    (degreeExpr v).eval (graphInput δ R g) = (degree g v : ℝ) := by
  rw [degreeExpr, sumExpr_eval, degree, Fintype.sum_prod_type, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [sumExpr_eval, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro b _
  by_cases hi : a = v ∨ b = v <;>
    simp [incident, hi, Expr.eval, graphInput, Nat.cast_ite]

theorem equalExpr_eval (δ R : ℝ) (g : Graph n) (v : Fin n) (k : ℕ) :
    (equalExpr v k).eval (graphInput δ R g) = if degree g v = k then 1 else 0 := by
  simp only [equalExpr, Expr.eval, degreeExpr_eval, natExpr_eval, Nat.cast_le]
  split_ifs <;> first | rfl | omega

theorem freqExpr_eval (δ R : ℝ) (g : Graph n) (k : ℕ) :
    (freqExpr n k).eval (graphInput δ R g) = freq k g := by
  simp only [freqExpr, Expr.eval, natExpr_eval, sumExpr_eval, equalExpr_eval, freq]

theorem graphSlot_eval (δ R : ℝ) (g : Graph n) (v : Fin n) :
    (fun a : FitSlot ℓ => (graphSlot v a).eval (graphInput δ R g)) =
      fitInput (NetFit.scale δ R) (δ,R,histogram ℓ g) (degree g v) := by
  funext a
  match a with
  | .inl .lower => rfl
  | .inl .upper => rfl
  | .inl (.freq k) => exact freqExpr_eval δ R g k.val
  | .inr false => rfl
  | .inr true => exact degreeExpr_eval δ R g v

theorem degreeExpr_safe (x : GraphSlot n → ℝ) (v : Fin n) : (degreeExpr v).safe x := by
  unfold degreeExpr
  apply sumExpr_safe
  intro a
  apply sumExpr_safe
  intro b
  unfold incident
  split <;> trivial

theorem freqExpr_safe (x : GraphSlot n → ℝ) (hn : 0 < n) (k : ℕ) :
    (freqExpr n k).safe x := by
  rw [freqExpr, Expr.safe, natExpr_eval]
  refine ⟨sumExpr_safe ?_, natExpr_safe _ _, by exact_mod_cast hn⟩
  intro i
  exact ⟨degreeExpr_safe x i, natExpr_safe x k,
    ⟨natExpr_safe x k, degreeExpr_safe x i, trivial, trivial⟩, trivial⟩

theorem graphSlot_safe (x : GraphSlot n → ℝ) (v : Fin n) (a : FitSlot ℓ) :
    (graphSlot v a).safe x := by
  match a with
  | .inl .lower => trivial
  | .inl .upper => trivial
  | .inl (.freq k) => exact freqExpr_safe x (Nat.zero_lt_of_lt v.isLt) k.val
  | .inr false => trivial
  | .inr true => exact degreeExpr_safe x v

def degreeCost (n : ℕ) := n * (n * (1 + 1) + 1 + 1) + 1
def equalCost (ℓ n : ℕ) := 2 * degreeCost n + 2 * (2 * (2*ℓ) + 1) + 5
def freqCost (ℓ n : ℕ) := n * (equalCost ℓ n + 1) + 1 + (2*n+1) + 1
def graphSlotCost (ℓ n : ℕ) := 1 + degreeCost n + freqCost ℓ n

theorem degreeExpr_ops (v : Fin n) : (degreeExpr v).ops ≤ degreeCost n := by
  unfold degreeExpr degreeCost
  apply sumExpr_ops
  intro a
  apply sumExpr_ops
  intro b
  unfold incident
  split <;> exact le_rfl

theorem equalExpr_ops (v : Fin n) (j : Fin (2*ℓ)) :
    (equalExpr v j.val).ops ≤ equalCost ℓ n := by
  simp only [equalExpr, Expr.ops, natExpr_ops, equalCost]
  have := degreeExpr_ops v
  omega

theorem freqExpr_ops (n : ℕ) (j : Fin (2*ℓ)) : (freqExpr n j.val).ops ≤ freqCost ℓ n := by
  rw [freqExpr, Expr.ops, natExpr_ops]
  exact Nat.add_le_add_right (Nat.add_le_add_right (sumExpr_ops (fun i => equalExpr_ops i j)) _) _

theorem graphSlot_ops (v : Fin n) (a : FitSlot ℓ) :
    (graphSlot v a).ops ≤ graphSlotCost ℓ n := by
  unfold graphSlotCost
  have hu : 1 ≤ 1 + degreeCost n + freqCost ℓ n := by omega
  match a with
  | .inl .lower => exact hu
  | .inl .upper => exact hu
  | .inl (.freq k) => exact (freqExpr_ops n k).trans (by omega)
  | .inr false => exact hu
  | .inr true => exact (degreeExpr_ops v).trans (by omega)

def graphCost (d ℓ n : ℕ) := fittedCost d ℓ n * (graphSlotCost ℓ n + 1)

variable [NeZero ℓ]

def graphPosterior {d : ℕ} (hd : 0 < d) (v : Fin n) (i : Fin ℓ) : Expr (GraphSlot n) :=
  (fitted hd n i).bind (graphSlot v)

theorem graphPosterior_ops {d : ℕ} (hd : 0 < d) (v : Fin n) (i : Fin ℓ) :
    (graphPosterior hd v i).ops ≤ graphCost d ℓ n :=
  (Expr.ops_bind (graphSlot_ops v) _).trans
    (Nat.mul_le_mul_right _ (fitted_ops hd (Nat.zero_lt_of_lt v.isLt) i))

/-- The generator uses the natural scale, dimensions and two indices.
The same expression is correct and safe on every Boolean graph input. -/
theorem graph_posterior (hδ : 0 < δ) (hR : δ ≤ R) (hη : InBox δ R η)
    (g : Graph n) (v : Fin n) (i : Fin ℓ) :
    let e := graphPosterior (NetFit.scale_pos δ R) v i
    let θ := UniformFit.fit δ R n (histogram ℓ g)
    e.eval (graphInput δ R g) = Degree.posterior θ (degree g v) i ∧
      e.safe (graphInput δ R g) ∧ e.ops ≤ graphCost (NetFit.scale δ R) ℓ n := by
  have hn := Nat.zero_lt_of_lt v.isLt
  have hk : degree g v ≤ n^2 := by
    calc
      _ ≤ ∑ _ : Edge n, (1 : ℕ) := Finset.sum_le_sum fun _ _ => by split <;> omega
      _ = _ := by simp [Edge, sq]
  have hf := fitted_spec hδ hR hη hn (histogram ℓ g) hk i
  refine ⟨?_, ?_, graphPosterior_ops _ v i⟩
  · rw [graphPosterior, Expr.eval_bind, graphSlot_eval]
    exact hf.1
  · rw [graphPosterior]
    apply Expr.safe_bind _ (graphSlot_safe _ _)
    rw [graphSlot_eval]
    exact hf.2.1

end GraphClustering.UniformDyadic
