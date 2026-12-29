module

public import UniformPacketWeights
public import GraphPacketInput

/-! A packet contains the finite score code and the arithmetic instructions for
combining the levels and replicates. Its inputs are the feature matrices and
one positive-scale test and normalized matrix per replicate. -/

@[expose] public section
namespace GraphClustering.UniformPacket

open GraphClustering.Cycle NetEval UniformDyadic

variable {m n p j : ℕ}

abbrev Matrices (m n : ℕ) := Fin m → ℝ × Path.Mat n

structure Program (m n p : ℕ) where
  M : ℕ
  scores : List (Uniform.Score.Code n p)
  dot : Expr (Fin M)
  combine : Expr (Fin m)
  time : Expr Empty
  fee : Expr Empty

def generate (m n p j : ℕ) : Program m n p where
  M := 4^j
  scores := Uniform.Score.generate n p (4^j)
  dot := weights (4^j)
  combine := sumExpr m Expr.var
  time := clock m (4^j)
  fee := penalty j

/-- Wire the same triangle twice, so that symmetry is guaranteed by construction. -/
noncomputable def reflect (H : Path.Mat n) : Path.Mat n :=
  Matrix.of fun i j => H (min i j) (max i j)

theorem reflect_symm (H : Path.Mat n) : (reflect H).IsSymm := by
  ext i j
  simp only [reflect,Matrix.transpose_apply,Matrix.of_apply,min_comm j i,max_comm j i]

theorem reflect_eq {H : Path.Mat n} (h : H.IsSymm) : reflect H = H := by
  ext i j
  rcases le_total i j with hij|hji
  · simp [reflect,min_eq_left hij,max_eq_right hij]
  · rw [reflect,Matrix.of_apply,min_eq_right hji,max_eq_left hji]
    exact congrArg (fun A => A i j) h

noncomputable def source (Z : Matrices m n) (Y : GraphSample.Data m n p) (r : Fin m) :
    ScoreInput n p :=
  ⟨reflect (Z r).2,noiseMatrix (Y.2 r).ofLp,reflect_symm _⟩

noncomputable def usable (Z : Matrices m n) : Bool :=
  (List.finRange m).all fun r => decide (0 < (Z r).1)

theorem usable_eq (Z : Matrices m n) : usable Z = true ↔ ∀ r, 0 < (Z r).1 := by
  simp [usable]

namespace Program
variable (c : Program m n p)

/-- Store the score outputs once before the scalar product. The length
condition in Safe ensures the default branch is never used. -/
noncomputable def registers (X : ScoreInput n p) : Fin c.M → ℝ :=
  let values := (Uniform.Score.execute X c.scores).toArray
  fun i => values[i.val]?.getD 0

noncomputable def study (X : ScoreInput n p) := c.dot.eval (c.registers X)

noncomputable def value (Z : Matrices m n) (Y : GraphSample.Data m n p) :=
  c.combine.eval fun r => c.study (source Z Y r)

noncomputable def eval (Z : Matrices m n) (Y : GraphSample.Data m n p) : Option ℝ :=
  if usable Z then some (c.value Z Y) else none

def Safe (Z : Matrices m n) (Y : GraphSample.Data m n p) :=
  c.time.safe Empty.elim ∧ c.fee.safe Empty.elim ∧
  c.combine.safe (fun r => c.study (source Z Y r)) ∧
  ∀ r, let X := source Z Y r
       Uniform.Score.Safe X c.scores ∧
       (Uniform.Score.execute X c.scores).length = c.M ∧ c.dot.safe (c.registers X)

/-- Every replicate pays for the test, input wiring, full score run and
scalar product. The two level offsets are charged at every packet. -/
def work :=
  m * (4 + n*n + n*p + c.M + Uniform.Score.operations c.scores + c.dot.ops) +
  c.combine.ops + c.time.ops + c.fee.ops + 4

end Program

theorem registers_eq (m j : ℕ) (X : ScoreInput n p) :
    (generate m n p j).registers X =
      (fun i : Fin (4^j) => cycle (i.val+1) X.H X.Y) := by
  funext i
  have he := ((Uniform.Score.lemma31 n p (4^j)).2 X).2
  simp [Program.registers,generate,he]

theorem generated_safe (j : ℕ) (Z : Matrices m n) (Y : GraphSample.Data m n p) :
    (generate m n p j).Safe Z Y := by
  refine ⟨clock_safe _ _,penalty_safe _,sumExpr_safe (fun _ => trivial),?_⟩
  intro r X
  obtain ⟨hs,he⟩ := (Uniform.Score.lemma31 n p (4^j)).2 X
  exact ⟨hs,by dsimp only [generate]; rw [he,List.length_ofFn],weights_safe _⟩

theorem value_eq (j : ℕ) (Z : Matrices m n) (Y : GraphSample.Data m n p)
    (h : ∀ r, (Z r).2.IsSymm) :
    (generate m n p j).value Z Y =
      ∑ r, weightedScore (4^j) (fun _ => 1) (Z r).2 (noiseMatrix (Y.2 r).ofLp) := by
  have hs (r : Fin m) : (generate m n p j).study (source Z Y r) =
      weightedScore (4^j) (fun _ => 1) (Z r).2 (noiseMatrix (Y.2 r).ofLp) := by
    rw [Program.study,registers_eq]
    exact (weights_eval (source Z Y r) (4^j)).trans
      (by simp only [source,reflect_eq (h r)])
  change (sumExpr m Expr.var).eval _ = _
  rw [sumExpr_eval]
  exact Finset.sum_congr rfl fun i _ => hs i

end GraphClustering.UniformPacket
