module

public import ReplicateJoint
public import Lemma22
public import CycleScaleScores

/-! Passage between path matrices, score coordinates and linear operators in the tests. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Probe GraphClustering.Angular GraphClustering.Cycle
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Replicate

variable {m n p : ℕ}
variable {H : Op n} {A : Path.Mat n}

def entries (H : Op n) : Path.Mat n := (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm H

def operator (A : Path.Mat n) : Op n := (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) A

theorem entries_operator (A : Path.Mat n) : entries (operator A) = A :=
  (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm_apply_apply _

theorem operator_entries (H : Op n) : operator (entries H) = H :=
  (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).apply_symm_apply _

theorem symm_entries (h : Sym H) : (entries H).IsSymm := by
  have hh := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr h
  exact Matrix.IsHermitian.isSymm (show IsSelfAdjoint (entries H) from
    hh.map (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm)

theorem symm_operator (h : A.IsSymm) : Sym (operator A) := by
  have ha : IsSelfAdjoint A := by
    change A.conjTranspose = A
    simp [h.eq]
  exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (ha.map (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)))

theorem trace_operator (A : Path.Mat n) : tr (operator A) = A.trace := by
  change LinearMap.trace ℝ (E n) (Matrix.toEuclideanLin A) = A.trace
  rw [LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin n) ℝ).toBasis,
    Matrix.toEuclideanLin_eq_toLin_orthonormal,LinearMap.toMatrix_toLin]

theorem trace_entries (H : Op n) : (entries H).trace = tr H := by
  rw [← trace_operator,operator_entries]

theorem trace_entries_pow (H : Op n) (k : ℕ) : (entries H ^ k).trace = tr (H ^ k) := by
  rw [← trace_entries,entries,entries,map_pow]

theorem trace_operator_pow (A : Path.Mat n) (k : ℕ) : tr (operator A ^ k) = (A ^ k).trace := by
  rw [← trace_entries_pow,entries_operator]

theorem operator_apply (A : Path.Mat n) (x : E n) :
    ((operator A) x).ofLp = A.mulVec x.ofLp := by
  rfl

theorem entries_apply (H : Op n) (x : E n) :
    (entries H).mulVec x.ofLp = (H x).ofLp := by
  rw [← operator_apply,operator_entries]

theorem operator_pow_apply (A : Path.Mat n) (x : E n) (k : ℕ) :
    ((operator A ^ k) x).ofLp = (A ^ k).mulVec x.ofLp := by
  rw [← operator_apply,operator,operator,map_pow]

theorem norm_dot (x : E n) : √(x.ofLp ⬝ᵥ x.ofLp) = ‖x‖ := by
  rw [EuclideanSpace.norm_eq]
  simp [dotProduct,sq]

theorem inner_dot (x y : E n) : x.ofLp ⬝ᵥ y.ofLp = ⟪x,y⟫ := by
  simp [dotProduct,PiLp.inner_apply,mul_comm]

theorem norm_operator (A : Path.Mat n) (x : E n) (k : ℕ) :
    ‖(operator A ^ k) x‖ = Path.length ((A ^ k).mulVec x.ofLp) := by
  rw [← norm_dot,operator_pow_apply]
  rfl

theorem form_operator (A : Path.Mat n) (x : E n) :
    ⟪x,operator A x⟫ = Path.form A x.ofLp := by
  rw [← inner_dot,operator_apply]
  rfl

theorem continuous_entries : Continuous (entries (n := n)) :=
  (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm.toLinearEquiv.continuous_of_finiteDimensional

theorem continuous_operator : Continuous (operator (n := n)) :=
  (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).toLinearEquiv.continuous_of_finiteDimensional


end GraphClustering.Replicate
end
