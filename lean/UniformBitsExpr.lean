module

public import UniformBitsReplace
public import UniformExpr
public import UniformPosteriorBits
public import PathColorCircuitBits

/-! Arithmetic expressions for a word's rank, left endpoint, and midpoint.
Only zero, one and two are charged as numeric literals. -/

@[expose] public section
open Finset
namespace GraphClustering.UniformBits
open GraphSample
variable {j k n m L R T : ℕ}
open GraphClustering.Uniform
variable {ι : Type}

theorem read_eq_rank (z : Fin k → Bool) : read z = UniformPosterior.rank z := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [read,UniformPosterior.rank,ih]
    cases z 0 <;> simp [Bool.toNat,add_comm]

theorem index_eq (n : ℕ) : index n = UniformPosterior.index n := by
  ext z
  exact (index_val z).trans (read_eq_rank z)

def readExpr : {k : ℕ} → (Fin k → ι) → Expr ι
  | 0, _ => .nat 0
  | k+1, f => .add (.var (f 0)) (.mul (.nat 2) (readExpr (k := k) (Fin.tail f)))

theorem readExpr_safe (x : ι → ℝ) (f : Fin k → ι) : (readExpr f).safe x := by
  induction k with
  | zero => trivial
  | succ k ih => exact ⟨trivial,trivial,ih _⟩

theorem readExpr_cost (f : Fin k → ι) : (readExpr f).cost = 6*k+1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [readExpr]
    simp only [Expr.cost,ih]
    omega

theorem readExpr_eval (x : ι → ℝ) (f : Fin k → ι) (z : Fin k → Bool)
    (h : ∀ i, x (f i) = Path.Color.bit (z i)) :
    (readExpr f).eval x = read z := by
  induction k with
  | zero => simp [readExpr,Expr.eval,read]
  | succ k ih =>
    rw [readExpr,read]
    simp only [Expr.eval,h,ih (Fin.tail f) (Fin.tail z) (fun i => h i.succ)]
    cases z 0 <;> simp [Path.Color.bit,Bool.toNat]

def endpointExpr (n : ℕ) (f : Fin (Path.Color.width (n^3)) → ι) : Expr ι :=
  .div (readExpr (k := width (n^3)) (fun i => f (Fin.cast (width_eq _) i)))
    (.pow (.nat 2) (width (n^3)))

def midpointExpr (n : ℕ) (f : Fin (Path.Color.width (n^3)) → ι) : Expr ι :=
  .div (.add (readExpr (k := width (n^3)) (fun i => f (Fin.cast (width_eq _) i)))
    (.div .one (.nat 2))) (.pow (.nat 2) (width (n^3)))

theorem endpointExpr_cost (n : ℕ) (f : Fin (Path.Color.width (n^3)) → ι) :
    (endpointExpr n f).cost ≤ 7*n^3+6 := by
  simp only [endpointExpr,Expr.cost,readExpr_cost]
  have := width_le (n^3)
  omega

theorem midpointExpr_cost (n : ℕ) (f : Fin (Path.Color.width (n^3)) → ι) :
    (midpointExpr n f).cost ≤ 7*n^3+12 := by
  simp only [midpointExpr,Expr.cost,readExpr_cost]
  have := width_le (n^3)
  omega

theorem endpointExpr_safe (x : ι → ℝ) (n : ℕ) (f : Fin (Path.Color.width (n^3)) → ι) :
    (endpointExpr n f).safe x := by
  simp [endpointExpr,Expr.safe,readExpr_safe,Expr.eval]

theorem midpointExpr_safe (x : ι → ℝ) (n : ℕ) (f : Fin (Path.Color.width (n^3)) → ι) :
    (midpointExpr n f).safe x := by
  simp [midpointExpr,Expr.safe,readExpr_safe,Expr.eval]

theorem readWordExpr_eval (x : ι → ℝ) (j : ℕ) (f : Fin (Path.Color.width j) → ι)
    (z : Path.Color.Word j) (h : ∀ i, x (f i) = Path.Color.bit (z i)) :
    (readExpr (k := width j) (fun i => f (Fin.cast (width_eq _) i))).eval x =
      readWord j z :=
  readExpr_eval _ _ (fun i => z (Fin.cast (width_eq j) i)) (fun _ => h _)

theorem endpointExpr_eval (x : ι → ℝ) (n : ℕ) (f : Fin (Path.Color.width (n^3)) → ι)
    (z : BitPosterior.Word n) (h : ∀ i, x (f i) = Path.Color.bit (z i)) :
    (endpointExpr n f).eval x = point z := by
  rw [endpointExpr,Expr.eval,readWordExpr_eval x _ f z h,point,BitPosterior.N_eq,
    Nat.cast_pow,Expr.eval,Expr.eval,width_eq]

theorem midpointExpr_eval (x : ι → ℝ) (n : ℕ) (f : Fin (Path.Color.width (n^3)) → ι)
    (z : BitPosterior.Word n) (h : ∀ i, x (f i) = Path.Color.bit (z i)) :
    (midpointExpr n f).eval x = UniformPosterior.point z := by
  rw [midpointExpr,Expr.eval,Expr.eval,readWordExpr_eval x _ f z h,readWord_eq,read_eq_rank]
  simp [UniformPosterior.point,BitPosterior.N_eq,Expr.eval,width_eq]

end GraphClustering.UniformBits
