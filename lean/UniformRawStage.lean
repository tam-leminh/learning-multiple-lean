module

public import UniformDraw
public import GraphPacketInput

/-! The endpoint weights and centered edge array come from a shared fit and
posterior pass. The endpoint register uses the path degree, including on
Boolean arrays with loops or both directions of an edge. -/

@[expose] public section
namespace GraphClustering.UniformRaw

open Degree NetEval Inference GraphSample UniformDyadic
variable {ℓ n L R : ℕ}

abbrev PairSource (ℓ : ℕ) := Fin ℓ ⊕ Fin ℓ

def average (ℓ : ℕ) : Expr (PairSource ℓ) :=
  sumExpr ℓ fun i => .mul (.var (.inl i)) (.var (.inr i))

def center (n : ℕ) : Expr (Fin 5) :=
  .sub (.add (.var 0) (.var 1))
    (.div (.mul (.mul (.var 2) (.var 3)) (.var 4)) (natExpr n))

def assemble (v w : Fin n) : Expr (Fin 4) :=
  .add (if v = w then .var 0 else .zero) (.mul (.mul (.var 1) (.var 2)) (.var 3))

structure Stage (ℓ n : ℕ) where
  pass : Pass ℓ n
  mean : Expr (AuxSlot ℓ)
  weight : Expr (PairSource ℓ)
  entry : Expr (Fin 5)
  join : Fin n → Fin n → Expr (Fin 4)

def stage (ℓ n : ℕ) [NeZero ℓ] {d : ℕ} (hd : 0 < d) : Stage ℓ n :=
  ⟨UniformDyadic.generate ℓ n hd, meanExpr ℓ, average ℓ, center n, assemble⟩

noncomputable section
namespace Stage

variable (S : Stage ℓ n) (F : Classes ℓ) (g : Graph n) (z : BitPosterior.Words n)

def fit := S.pass.fit.eval (S.pass.feed F g)

def input (v : Fin n) (u : Fin ℓ → ℝ) : PairSource ℓ → ℝ :=
  Sum.elim (fun i => S.pass.run F g z v (.endpoint i)) u

def edge (v w : Fin n) : Fin 5 → ℝ :=
  ![Path.bit (g (v,w)), Path.bit (g (w,v)), S.mean.eval (auxInput (S.fit F g) 0),
    S.pass.run F g z v .propensity, S.pass.run F g z w .propensity]

def matrix : Path.Mat n := Matrix.of fun v w => S.entry.eval (S.edge F g z v w)

def weightVec (u : Fin ℓ → ℝ) (v : Fin n) := S.weight.eval (S.input F g z v u)

def merge (e : Triple ℓ) (A : Path.Mat n) (v w : Fin n) : Fin 4 → ℝ :=
  ![S.weightVec F g z e.1 v, S.weightVec F g z e.2.1 v, A v w, S.weightVec F g z e.2.1 w]

def raw (e : Triple ℓ) (A : Path.Mat n) : Path.Mat n :=
  Matrix.of fun v w => (S.join v w).eval (S.merge F g z e A v w)

def Safe (e : Triple ℓ) (A : Path.Mat n) :=
  S.pass.Safe F g z ∧ S.mean.safe (auxInput (S.fit F g) 0) ∧
  ∀ v, S.weight.safe (S.input F g z v e.1) ∧ S.weight.safe (S.input F g z v e.2.1) ∧
    ∀ w, S.entry.safe (S.edge F g z v w) ∧ (S.join v w).safe (S.merge F g z e A v w)

/-- Each of the two weight vectors is stored once. The cost of the posterior
pass already includes the independent word bits. -/
def work :=
  S.pass.work + S.mean.ops + 2*n*S.weight.ops + n*n*S.entry.ops +
    ∑ v, ∑ w, (S.join v w).ops

end Stage

theorem center_eval (x : Fin 5 → ℝ) :
    (center n).eval x = x 0 + x 1 - x 2 * x 3 * x 4 / n := by
  simp only [center,Expr.eval,natExpr_eval]

theorem average_eval (x : PairSource ℓ → ℝ) :
    (average ℓ).eval x = ∑ i : Fin ℓ, x (.inl i) * x (.inr i) := by
  rw [average,sumExpr_eval]
  rfl

theorem assemble_eval (x : Fin 4 → ℝ) (v w : Fin n) :
    (assemble v w).eval x = (if v = w then x 0 else 0) + x 1 * x 2 * x 3 := by
  unfold assemble
  split <;> rfl

variable [NeZero ℓ] (F : Classes ℓ) (g : Graph n) (hn : 0 < n) (z : BitPosterior.Words n)
include hn

theorem matrix_eq :
    (stage ℓ n (NetFit.scale_pos F.δ F.R)).matrix F g z =
      Path.centered (BitPosterior.data F g z) := by
  obtain ⟨_,hf,ho⟩ := pass_correct F g hn z
  ext v w
  simp only [Stage.matrix,Matrix.of_apply,Stage.edge,Stage.fit,stage,center_eval,
    meanExpr_eval,hf,ho]
  rfl

theorem weight_eq (u : Fin ℓ → ℝ) (v : Fin n) :
    (stage ℓ n (NetFit.scale_pos F.δ F.R)).weightVec F g z u v =
      Degree.avg (CandidateNet.fit F g) u (Path.degree (BitPosterior.data F g z) v) := by
  obtain ⟨_,_,ho⟩ := pass_correct F g hn z
  simp only [Stage.weightVec,Stage.input,stage,average_eval,ho]
  rfl

theorem raw_eq (e : Triple ℓ) (C : Path.Color.Draws n L R) :
    (stage ℓ n (NetFit.scale_pos F.δ F.R)).raw F g z e
      (Path.Color.approximate (BitPosterior.data F g z) C e.2.2) =
    Path.Approx.raw (BitPosterior.data F g z) C (Path.fromTriple (CandidateNet.fit F g) e) := by
  ext v w
  simp only [Stage.raw,Matrix.of_apply,Stage.merge,weight_eq F g hn z]
  simp only [stage,assemble_eval]
  rfl

theorem stage_safe (e : Triple ℓ) (A : Path.Mat n) :
    (stage ℓ n (NetFit.scale_pos F.δ F.R)).Safe F g z e A := by
  refine ⟨(pass_correct F g hn z).1, sumExpr_safe fun _ => ⟨trivial,trivial⟩, ?_⟩
  intro v
  refine ⟨sumExpr_safe fun _ => ⟨trivial,trivial⟩,
    sumExpr_safe fun _ => ⟨trivial,trivial⟩, fun w => ⟨?_,?_⟩⟩
  · exact ⟨⟨trivial,trivial⟩,⟨⟨trivial,trivial⟩,trivial⟩,
      natExpr_safe _ _,by rw [natExpr_eval]; positivity⟩
  · simp [stage,assemble,Expr.safe,apply_ite]

omit [NeZero ℓ] hn in
theorem center_ops (n : ℕ) : (center n).ops = 2*n+11 := by
  simp only [center,Expr.ops,natExpr_ops]
  omega

omit [NeZero ℓ] hn in
theorem average_ops (ℓ : ℕ) : (average ℓ).ops ≤ ℓ*4+1 :=
  sumExpr_ops (a := 3) fun _ => le_rfl

omit [NeZero ℓ] hn in
theorem mean_ops (ℓ : ℕ) : (meanExpr ℓ).ops ≤ ℓ*4+1 :=
  sumExpr_ops (a := 3) fun _ => le_rfl

omit [NeZero ℓ] hn in
theorem assemble_ops (v w : Fin n) : (assemble v w).ops = 7 := by
  unfold assemble
  split <;> rfl

def stageBound (ℓ d n : ℕ) :=
  passBound d ℓ 1 * n^(2*(2*ℓ-1)+15) + (ℓ*4+1) + 2*n*(ℓ*4+1) +
    n*n*(2*n+11) + n*n*7

theorem stage_work (ℓ : ℕ) [NeZero ℓ] {d : ℕ} (hd : 0 < d) :
    (stage ℓ n hd).work ≤ stageBound ℓ d n := by
  simp only [Stage.work,stage,stageBound,center_ops,assemble_ops,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,smul_eq_mul,Nat.mul_assoc]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (pass_poly ℓ hd hn) (mean_ops ℓ))
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (average_ops ℓ)))) le_rfl) le_rfl

end
end GraphClustering.UniformRaw
