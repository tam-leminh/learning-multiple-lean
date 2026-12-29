module

public import GraphPacketInput
public import UniformTrialCandidate

/-! One shared reciprocal root for the whole path matrix. If the sum of
squares is zero the guarded reciprocal returns zero. The division node in
the unselected branch has a strictly positive divisor as well. -/

@[expose] public section
namespace GraphClustering.UniformRaw

open NetEval UniformDyadic
open UniformTrialCandidate (guarded guarded_eval guarded_safe)
variable {n : ℕ}

structure Output (n : ℕ) where
  raw : Path.Mat n
  scale : ℝ
  normalized : Path.Mat n

def Output.pair (o : Output n) := (o.scale, o.normalized)

def scaleCode (n : ℕ) : Expr (Fin n × Fin n) :=
  .div (sumExpr n fun i => sumExpr n fun j => .mul (.var (i,j)) (.var (i,j))) (natExpr n)

def rootCode : Expr Unit := guarded .one (.sqrt (.var ()))

def productCode : Expr (Fin 2) := .mul (.var 0) (.var 1)

structure Normalize (n : ℕ) where
  scale : Expr (Fin n × Fin n)
  root : Expr Unit
  product : Expr (Fin 2)

def normalize (n : ℕ) : Normalize n := ⟨scaleCode n,rootCode,productCode⟩

def Normalize.work (P : Normalize n) :=
  P.scale.ops + P.root.ops + n*n*P.product.ops

noncomputable section

namespace Normalize

variable (P : Normalize n) (A : Path.Mat n)

def size := P.scale.eval fun ij => A ij.1 ij.2
def reciprocal := P.root.eval fun _ => P.size A
def apply (v w : Fin n) := P.product.eval ![P.reciprocal A,A v w]

def run : Output n := ⟨A,P.size A,Matrix.of (P.apply A)⟩

def Safe :=
  P.scale.safe (fun ij => A ij.1 ij.2) ∧ P.root.safe (fun _ => P.size A) ∧
    ∀ v w, P.product.safe ![P.reciprocal A,A v w]

end Normalize

theorem scaleCode_eval (A : Path.Mat n) :
    (normalize n).size A = (∑ v, ∑ w, A v w ^ 2) / n := by
  simp only [Normalize.size,normalize,scaleCode,Expr.eval,sumExpr_eval,natExpr_eval,sq]

theorem scaleCode_nonneg (A : Path.Mat n) : 0 ≤ (normalize n).size A := by
  rw [scaleCode_eval]
  positivity

theorem scale_eq (A : Path.Mat n) (hA : A.IsSymm) : (normalize n).size A = Path.Z A := by
  rw [scaleCode_eval,Path.Z,Path.trace_sq A hA]

theorem rootCode_eval (A : Path.Mat n) :
    (normalize n).reciprocal A = (Real.sqrt ((normalize n).size A))⁻¹ := by
  change (guarded (.one : Expr Unit) (.sqrt (.var ()))).eval
    (fun _ => (normalize n).size A) = _
  rw [guarded_eval _ _ _ (by change 0 ≤ Real.sqrt _; exact Real.sqrt_nonneg _)]
  exact one_div _

theorem normalize_safe (A : Path.Mat n) (hn : 0 < n) : (normalize n).Safe A := by
  refine ⟨⟨sumExpr_safe fun _ => sumExpr_safe fun _ => ⟨trivial,trivial⟩,
      natExpr_safe _ _,by rw [natExpr_eval]; positivity⟩,
    guarded_safe (x := .one) (y := .sqrt (.var ())) trivial
      ⟨trivial,scaleCode_nonneg A⟩, fun _ _ => ⟨trivial,trivial⟩⟩

theorem normalize_correct (A : Path.Mat n) (hA : A.IsSymm) :
    (normalize n).run A = ⟨A,Path.Z A,Path.normalized A⟩ := by
  rw [Normalize.run,scale_eq A hA]
  congr 1
  ext v w
  simp only [Matrix.of_apply,Normalize.apply,rootCode_eval,scale_eq A hA]
  rfl

theorem normalize_entries (A : Path.Mat n) (hA : A.IsSymm) :
    ((normalize n).run A).normalized =
      Replicate.entries (Replicate.operator (Path.normalized A)) := by
  rw [normalize_correct A hA,Replicate.entries_operator]

end

def normalizeBound (n : ℕ) := (n * (n * 4 + 1 + 1) + 1 + (2*n+1) + 1) + 14 + n*n*3

theorem scaleCost (n : ℕ) :
    (scaleCode n).ops ≤ n * (n * 4 + 1 + 1) + 1 + (2*n+1) + 1 := by
  rw [scaleCode,Expr.ops,natExpr_ops]
  exact Nat.add_le_add_right (Nat.add_le_add_right
    (sumExpr_ops fun _ => sumExpr_ops (a := 3) fun _ => le_rfl) _) _

theorem normalize_work (n : ℕ) : (normalize n).work ≤ normalizeBound n := by
  exact Nat.add_le_add_right (Nat.add_le_add_right (scaleCost n) _) _

end GraphClustering.UniformRaw
