module

public import UniformSlotMatrixBase

/-! Reading numerator and denominator slots of the corrected-trace score program. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
namespace GraphClustering.Uniform.Score
open GraphClustering.Cycle GraphClustering.Cycle.Compute

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [Ordered ι] [Ordered κ] {B : ℕ}

def numEntries (t : ι × κ → ℕ) (n : ℕ) (z w : Fin (n+1)) :=
  shiftedExpr (matrixVar κ) (offsetVar t) z w

def denEntries (t : ι × κ → ℕ) (n : ℕ) (z : Feature → Fin (n+1)) :=
  pairExpr (matrixVar κ) (offsetVar t) z

variable (H : Matrix ι ι ℝ) (y : ι × κ → ℝ)

noncomputable def numRun (t : ι × κ → ℕ) (n : ℕ) (z w : Fin (n+1)) :=
  matrixRun (matrixInput H y) (numEntries t n z w) false n

noncomputable def denRun (t : ι × κ → ℕ) (n : ℕ) (z : Feature → Fin (n+1)) :=
  matrixRun (matrixInput H y) (denEntries t n z) true n

theorem numRun_eq (t : ι × κ → ℕ) (n : ℕ) (z w : Fin (n+1)) :
    numRun H y t n z w = read H y (.num t n z w) := by
  rw [numRun,matrixRun,Trace.run_numerator,read]
  simp only [numEntries,eval_shiftedExpr,matrixVar,offsetVar,Expr.eval,matrixInput]
  rfl

theorem denRun_eq (hH : H.IsSymm) (t : ι × κ → ℕ) (n : ℕ) (z : Feature → Fin (n+1)) :
    denRun H y t n z = read H y (.den t n z) := by
  rw [denRun,matrixRun,read,← Trace.run_mg _ (pairCov_symm κ H hH) _ (pairQ_symm ..),
    Trace.product_eq]
  simp only [denEntries,eval_pairExpr,matrixVar,offsetVar,Expr.eval,matrixInput]
  rfl

def numSafe (t : ι × κ → ℕ) (n : ℕ) (z w : Fin (n+1)) :=
  matrixSafe (matrixInput H y) (numEntries t n z w) false n

def denSafe (t : ι × κ → ℕ) (n : ℕ) (z : Feature → Fin (n+1)) :=
  matrixSafe (matrixInput H y) (denEntries t n z) true n

theorem num_safe (t : ι × κ → ℕ) (n : ℕ) (z w : Fin (n+1)) :
    numSafe H y t n z w :=
  matrix_safe _ _ _ _ (fun i j => safe_shiftedExpr _ _ _ z w i j
    (fun _ _ => trivial) (fun _ => ⟨trivial,trivial⟩))

theorem den_safe (t : ι × κ → ℕ) (n : ℕ) (z : Feature → Fin (n+1)) :
    denSafe H y t n z :=
  matrix_safe _ _ _ _ (fun i j => safe_pairExpr _ _ _ z i j
    (fun _ _ => trivial) (fun _ => ⟨trivial,trivial⟩))

def numWork (t : ι × κ → ℕ) (n : ℕ) (z w : Fin (n+1)) :=
  matrixWork (numEntries t n z w) false n

def denWork (t : ι × κ → ℕ) (n : ℕ) (z : Feature → Fin (n+1)) :=
  matrixWork (denEntries t n z) true n

theorem num_work (hB : 10 ≤ B) (hα : 2*(Fintype.card ι + Fintype.card κ) ≤ B)
    (t : ι × κ → ℕ) (n : ℕ) (z w : Fin (n+1)) (hv : valid B (.num t n z w)) :
    numWork t n z w ≤ B^8 := by
  obtain ⟨ht,hn⟩ := hv
  apply matrix_work hB (by rw [Fintype.card_sum]; omega) _ _ hn
  exact cost_shiftedExpr (matrixVar κ) (offsetVar t) hB hα
    (fun _ _ => by simp [matrixVar,Expr.cost]; omega) (cost_offsetVar hB t ht) hn z w

theorem den_work (hB : 10 ≤ B) (hα : 2*(Fintype.card ι + Fintype.card κ) ≤ B)
    (t : ι × κ → ℕ) (n : ℕ) (z : Feature → Fin (n+1)) (hv : valid B (.den t n z)) :
    denWork t n z ≤ B^8 := by
  obtain ⟨ht,hn⟩ := hv
  apply matrix_work hB (by simpa [PairSpace] using hα) _ _ hn
  exact cost_pairExpr (matrixVar κ) (offsetVar t) hB hα
    (fun _ _ => by simp [matrixVar,Expr.cost]; omega) (cost_offsetVar hB t ht) hn z

end GraphClustering.Uniform.Score
