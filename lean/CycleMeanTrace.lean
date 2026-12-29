module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.Ring

/-! Appendix P. The trace polynomial of a cycle and its value at a rank-one shift. -/

@[expose] public section
open Matrix
namespace GraphClustering.Cycle
noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]

/-- One indeterminate for each matrix entry. All visits to an entry use the same variable. -/
def entries (ι κ : Type*) : Matrix ι κ (MvPolynomial (ι × κ) ℝ) :=
  Matrix.of fun i j => MvPolynomial.X (i, j)

/-- The unnormalised trace before replacing the powers of each variable by Hermite polynomials. -/
def tracePolynomial (κ : Type*) [Fintype κ] (H : Matrix ι ι ℝ) (k : ℕ) :
    MvPolynomial (ι × κ) ℝ :=
  trace ((H.map MvPolynomial.C * entries ι κ * (entries ι κ)ᵀ) ^ k)

theorem eval_tracePolynomial (H : Matrix ι ι ℝ) (Y : Matrix ι κ ℝ) (k : ℕ) :
    MvPolynomial.eval (fun e : ι × κ => Y e.1 e.2) (tracePolynomial κ H k) =
      trace ((H * Y * Yᵀ) ^ k) := by
  let ev := MvPolynomial.eval (fun e : ι × κ => Y e.1 e.2)
  have hH : (H.map MvPolynomial.C).map ev = H := by
    ext i j
    simp [ev]
  have hY : (entries ι κ).map ev = Y := by
    ext i j
    simp [ev, entries]
  rw [tracePolynomial, AddMonoidHom.map_trace, Matrix.map_pow, Matrix.map_mul,
    Matrix.map_mul, transpose_map, hH, hY]

theorem trace_vecMulVec_pow (v w : ι → ℝ) {k : ℕ} (hk : 0 < k) :
    trace (vecMulVec v w ^ k) = (w ⬝ᵥ v) ^ k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  clear hk
  have hpow : vecMulVec v w ^ (j + 1) = (w ⬝ᵥ v) ^ j • vecMulVec v w := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ _ (j + 1), ih, Matrix.smul_mul, vecMulVec_mul_vecMulVec,
        vecMulVec_smul, smul_smul, pow_succ]
  rw [Nat.succ_eq_add_one, hpow, trace_smul, trace_vecMulVec, smul_eq_mul,
    dotProduct_comm v w, pow_succ]

/-- The deterministic matrix added to the standard normal noise, with N = √(np). -/
def shift (N ν : ℝ) (X : ι → ℝ) (U : κ → ℝ) : Matrix ι κ ℝ :=
  Real.sqrt (N * ν) • vecMulVec X U

/-- The scalar ϛ in the score. The last dot product is the squared Euclidean norm of U. -/
def signal (H : Matrix ι ι ℝ) (ν : ℝ) (X : ι → ℝ) (U : κ → ℝ) : ℝ :=
  ν * (X ⬝ᵥ (H *ᵥ X)) * (U ⬝ᵥ U)

theorem normalized_trace_shift (H : Matrix ι ι ℝ) {N ν : ℝ} (hN : 0 < N) (hν : 0 ≤ ν)
    (X : ι → ℝ) (U : κ → ℝ) {k : ℕ} (hk : 0 < k) :
    trace ((H * shift N ν X U * (shift N ν X U)ᵀ) ^ k) / N ^ k =
      signal H ν X U ^ k := by
  rw [shift, transpose_smul, transpose_vecMulVec, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.smul_mul, mul_vecMulVec H, vecMulVec_mul_vecMulVec, vecMulVec_smul, smul_smul,
    Real.mul_self_sqrt (mul_nonneg hN.le hν), smul_smul, smul_pow, trace_smul,
    trace_vecMulVec_pow _ _ hk, smul_eq_mul, ← mul_pow, ← div_pow]
  congr 1
  rw [div_eq_iff hN.ne', signal]
  ring

end
end GraphClustering.Cycle
