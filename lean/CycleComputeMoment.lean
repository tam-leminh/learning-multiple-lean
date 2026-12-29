module

public import CycleComputeSeries

/-! Lemma 31. A purely polynomial Gaussian quadratic-form calculation by integration by parts. The same coefficient recurrence holds with arbitrary symmetric K. -/

@[expose] public section
noncomputable section
open Finset Matrix MvPolynomial
open scoped Classical
namespace GraphClustering.Cycle.Compute

variable {σ : Type} [Fintype σ]


/-- The coefficient of t^k in the Gaussian moment generating function of xᵀQx/2. -/
def mg (K Q : Matrix σ σ ℝ) (k : ℕ) : ℝ := heat K 0 (ep (quadPoly Q) k)

def mgTwo (K Q : Matrix σ σ ℝ) (k : ℕ) : Matrix σ σ ℝ :=
  Matrix.of fun i j => heat K 0 (X i * (X j * ep (quadPoly Q) k))

@[simp]
theorem mg_zero (K Q : Matrix σ σ ℝ) : mg K Q 0 = 1 := by simp [mg]

theorem stein (K : Matrix σ σ ℝ) (hK : K.IsSymm) (i j : σ) (P : Poly σ) :
    heat K 0 (X i * (X j * P)) =
      heat K 0 P * K i j + ∑ b, K i b * heat K 0 (X j * pderiv b P) := by
  rw [heat_X _ hK]
  simp only [Pi.zero_apply, zero_mul, zero_add, drift_apply, pderiv_mul, pderiv_X,
    Pi.single_apply, map_sum, map_smul, map_add, ite_mul, one_mul, apply_ite (heat _ _),
    map_zero, smul_eq_mul, mul_add, sum_add_distrib, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
  rw [mul_comm]

theorem mgTwo_zero (K : Matrix σ σ ℝ) (hK : K.IsSymm) (Q : Matrix σ σ ℝ) :
    mgTwo K Q 0 = K := by
  ext i j
  rw [mgTwo, of_apply, stein _ hK]
  simp

theorem heat_X_linForm (K : Matrix σ σ ℝ) (a : σ → ℝ) (j : σ) (P : Poly σ) :
    heat K 0 (X j * (linForm a * P)) = ∑ l, a l * heat K 0 (X l * (X j * P)) := by
  simp only [linForm, sum_mul, mul_sum, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [show X j * (C (a i) * X i * P) = C (a i) * (X i * (X j * P)) by ring,
    ← smul_eq_C_mul, map_smul, smul_eq_mul]

theorem mgTwo_succ (K : Matrix σ σ ℝ) (hK : K.IsSymm)
    (Q : Matrix σ σ ℝ) (hQ : Q.IsSymm) (k : ℕ) :
    mgTwo K Q (k+1) = mg K Q (k+1) • K + K * (Q * mgTwo K Q k) := by
  ext i j
  rw [mgTwo, of_apply, stein _ hK]
  simp only [ep_pd, quadPoly_pd _ hQ, heat_X_linForm, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, mgTwo, of_apply, mg]

theorem mg_succ (K Q : Matrix σ σ ℝ) (k : ℕ) :
    ((k:ℝ)+1) * mg K Q (k+1) = 2⁻¹ * trace (Q * mgTwo K Q k) := by
  rw [mg, ← smul_eq_mul, ← map_smul, ep_succ]
  rw [quadPoly]
  rw [mul_assoc, ← smul_eq_C_mul, map_smul, smul_eq_mul, sum_mul, map_sum]
  simp only [mul_assoc, heat_X_linForm, trace, diag_apply, Matrix.mul_apply, mgTwo, of_apply]
  rfl

variable [DecidableEq σ]

theorem mgTwo_sum (K : Matrix σ σ ℝ) (hK : K.IsSymm)
    (Q : Matrix σ σ ℝ) (hQ : Q.IsSymm) (k : ℕ) :
    mgTwo K Q k = ∑ i ∈ range (k+1), mg K Q (k-i) • ((K * Q)^i * K) := by
  induction k with
  | zero => simp [mgTwo_zero K hK]
  | succ k ih =>
    rw [mgTwo_succ _ hK _ hQ, ih, ← Matrix.mul_assoc, Matrix.mul_sum, sum_range_succ' _ (k+1)]
    simp only [Nat.succ_sub_succ_eq_sub, Matrix.mul_smul, pow_succ', Matrix.mul_assoc,
      Nat.sub_zero, pow_zero, Matrix.one_mul]
    rw [add_comm]

theorem mg_trace (K : Matrix σ σ ℝ) (hK : K.IsSymm)
    (Q : Matrix σ σ ℝ) (hQ : Q.IsSymm) (k : ℕ) :
    mg K Q (k+1) = (2⁻¹ / (k+1:ℝ)) *
      ∑ i ∈ range (k+1), trace ((K * Q)^(i+1)) * mg K Q (k-i) := by
  have hh := mg_succ K Q k
  rw [mgTwo_sum K hK Q hQ, Matrix.mul_sum, Matrix.trace_sum] at hh
  rw [div_mul_eq_mul_div, eq_div_iff (by positivity), mul_comm, hh]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_smul, trace_smul, smul_eq_mul, Matrix.trace_mul_cycle', ← Matrix.mul_assoc,
    ← pow_succ', mul_comm]

theorem mg_reciprocal {ι : Type} [Fintype ι] [DecidableEq ι]
    (K : Matrix σ σ ℝ) (hK : K.IsSymm) (Q : Matrix σ σ ℝ) (hQ : Q.IsSymm)
    (A : Matrix ι ι ℝ) (h : ∀ i : ℕ, trace ((K * Q)^i) = 2 * trace (A^i)) (k : ℕ) :
    mg K Q k = PowerSeries.coeff k (reciprocal A) := by
  unfold reciprocal
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [mg_trace K hK Q hQ, coeff_integrate_succ, smul_eq_mul, mul_sum, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [h, coeff_traces, ih _ (show k-i < k+1 by omega)]
      ring

/-- A single quadrature rule works simultaneously for every quadratic form
up to the specified degree. The resulting large sum will cancel algebraically. -/
theorem mg_grid (K : Matrix σ σ ℝ) (d : ℕ) :
    ∃ w : (σ → Fin (2*d+1)) → ℝ, ∀ Q : Matrix σ σ ℝ, ∀ k ≤ d,
      mg K Q k = ∑ z, w z * ((k.factorial : ℝ)⁻¹ * quad Q (node z)^k) := by
  classical
  obtain ⟨w,hw⟩ := quadrature (heat K 0) (2*d)
  refine ⟨w,fun Q k hk => ?_⟩
  have hdeg := (ep_deg (quadPoly Q) k).trans
    ((Nat.mul_le_mul hk (quadPoly_deg _)).trans (Nat.mul_comm d 2).le)
  rw [mg, hw _ hdeg]
  simp only [ep, map_mul, map_pow, eval_C, quadPoly_eval]

end GraphClustering.Cycle.Compute
end
