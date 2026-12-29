module

public import UniformDyadicBase
public import TrialCostInput
public import GraphSweepCost

/-! Trial attenuation from the level index and the fixed upper endpoint.
The generator expands all integer constants and charges both square roots,
including in the degenerate case of the last grid point. -/

@[expose] public section
namespace GraphClustering.UniformAttenuation

open NetEval UniformDyadic TrialSearch Real GraphSweepCost
variable {n p : ℕ} {Λ : ℝ}

inductive Port where
  | upper
  | observation
  | noise

abbrev E := Expr Port

def base : E := .div .one (.mul (natExpr 2) (.var .upper))

def sigma (i : Fin (n+1)) : E :=
  .add base (.div (.mul (.sub .one base) (natExpr i.val)) (natExpr n))

def generate (i : Fin (n+1)) : E :=
  let t := Expr.sqrt (sigma i)
  .add (.mul (.sqrt t) (.var .observation))
    (.mul (.sqrt (.sub .one t)) (.var .noise))

def input (Λ a b : ℝ) : Port → ℝ
  | .upper => Λ
  | .observation => a
  | .noise => b

theorem base_eval (Λ a b : ℝ) : base.eval (input Λ a b) = 1/(2*Λ) := by
  simp [base,Expr.eval,natExpr_eval,input]

theorem base_safe (hΛ : 1 ≤ Λ) (a b : ℝ) : base.safe (input Λ a b) := by
  have h : 0 < Λ := lt_of_lt_of_le zero_lt_one hΛ
  simp [base,Expr.safe,Expr.eval,natExpr_safe,natExpr_eval,input,h]

theorem sigma_eval (i : Fin (n+1)) (Λ a b : ℝ) :
    (sigma i).eval (input Λ a b) = level Λ i := by
  simp only [sigma,Expr.eval,base_eval,natExpr_eval,level]

theorem sigma_safe (hn : 0 < n) (hΛ : 1 ≤ Λ) (i : Fin (n+1)) (a b : ℝ) :
    (sigma i).safe (input Λ a b) := by
  simp [sigma,Expr.safe,natExpr_safe,base_safe hΛ,natExpr_eval,hn]

theorem generate_safe (hn : 0 < n) (hΛ : 1 ≤ Λ) (i : Fin (n+1)) (a b : ℝ) :
    (generate i).safe (input Λ a b) := by
  have h : 0 < Λ := lt_of_lt_of_le zero_lt_one hΛ
  have hs := level_bounds hΛ i
  have hs₁ : 0 ≤ level Λ i := le_trans (by positivity) hs.1
  have hs₂ : √(level Λ i) ≤ 1 := (Real.sqrt_le_one).mpr hs.2
  have ht := sigma_safe hn hΛ i a b
  simp only [generate,Expr.safe,Expr.eval,sigma_eval]
  exact ⟨⟨⟨⟨ht,hs₁⟩,Real.sqrt_nonneg _⟩,trivial⟩,
    ⟨⟨⟨trivial,ht,hs₁⟩,sub_nonneg.mpr hs₂⟩,trivial⟩⟩

noncomputable def run (e : E) (Λ : ℝ) (Y Z : Angular.Data n p) (i : Fin n) (j : Fin p) :=
  e.eval (input Λ (Y (i,j)) (Z (i,j)))

theorem run_eq (h : Fin (n+1)) (Λ : ℝ) (Y Z : Angular.Data n p) :
    run (generate h) Λ Y Z =
      fun i j => attenuated (level Λ h) Y Z (TrialCost.e j) i := by
  funext i j
  rw [run,attenuated,TrialCost.matrix_e]
  simp only [generate,Expr.eval,sigma_eval,input]
  rfl

def work (n p : ℕ) := n * p * (8*n+64)

theorem work_poly : Poly work :=
  (rows.mul cols).mul (((const 8).mul rows).add (const 64))

theorem work_le (h : Fin (n+1)) (p : ℕ) :
    n * p * (generate h).ops ≤ work n p := by
  refine Nat.mul_le_mul_left _ ?_
  simp only [generate,sigma,base,Expr.ops,natExpr_ops]
  omega

end GraphClustering.UniformAttenuation
