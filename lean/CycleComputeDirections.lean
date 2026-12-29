module

public import CycleComputePull

/-! Lemma 31. Extraction along the two auxiliary scalar directions. Only integer samples in each direction are needed. -/

@[expose] public section
noncomputable section
open Finset Matrix MvPolynomial
open scoped Classical
namespace GraphClustering.Cycle.Compute

variable {σ : Type} [Fintype σ]


def line (y a : σ → ℝ) : Poly σ →+* Polynomial ℝ :=
  eval₂Hom Polynomial.C (fun j => Polynomial.C (y j) + Polynomial.C (a j) * Polynomial.X)

theorem drift_mul (a : σ → ℝ) (P Q : Poly σ) :
    drift a (P*Q) = drift a P * Q + P * drift a Q := by
  simp only [drift_apply, pderiv_mul, smul_add, sum_mul, mul_sum, smul_mul_assoc,
    mul_smul_comm, sum_add_distrib]

theorem drift_X (a : σ → ℝ) (j : σ) : drift a (X j) = C (a j) := by
  simp [drift_apply, Pi.single_apply, smul_eq_C_mul]

theorem drift_deg (a : σ → ℝ) (j : ℕ) (P : Poly σ) :
    ((drift a ^ j) P).totalDegree ≤ P.totalDegree := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_apply_eq_comp, drift_apply]
    exact totalDegree_finsetSum_le fun i _ => (totalDegree_smul_le ..).trans
      ((pd_deg ..).trans ((Nat.sub_le ..).trans ih))

omit [Fintype σ] in
theorem line_X (y a : σ → ℝ) (i : σ) :
    line y a (X i) = Polynomial.C (y i) + Polynomial.C (a i) * Polynomial.X := by
  simp [line]

omit [Fintype σ] in
theorem line_eval (y a : σ → ℝ) (z : ℝ) (P : Poly σ) :
    (line y a P).eval z = eval (y + z • a) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [line]
  | add _ _ ha hb => simp [ha,hb]
  | mul_X _ j h => simp [line_X, h, mul_comm z]

theorem line_deriv (y a : σ → ℝ) (P : Poly σ) :
    Polynomial.derivative (line y a P) = line y a (drift a P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [line, drift_apply]
  | add _ _ ha hb => simp [ha,hb]
  | mul_X _ j h =>
    rw [map_mul, Polynomial.derivative_mul, h, drift_mul, drift_X]
    simp [line]

omit [Fintype σ] in
theorem line_deg (y a : σ → ℝ) (P : Poly σ) :
    (line y a P).natDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum, map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro d hd
  unfold line
  rw [eval₂Hom_monomial, Finsupp.prod]
  refine (Polynomial.natDegree_C_mul_le ..).trans ((Polynomial.natDegree_prod_le ..).trans ?_)
  refine le_trans ?_ (le_totalDegree hd)
  apply sum_le_sum
  intro i _
  have hh : (Polynomial.C (y i) + Polynomial.C (a i) * Polynomial.X).natDegree ≤ 1 :=
    Polynomial.natDegree_add_le .. |>.trans
      (max_le (by simp) ((Polynomial.natDegree_C_mul_le ..).trans (by simp)))
  exact Polynomial.natDegree_pow_le.trans ((Nat.mul_le_mul_left _ hh).trans (mul_one _).le)

theorem eval_drift {r : ℕ} (m : ℕ) (y a : σ → ℝ) (P : Poly σ) (h : P.totalDegree ≤ r) :
    eval y ((drift a ^ m) P) = ∑ z : Fin (r+1), (m.factorial * weights r m z) *
        eval (y + (z.val : ℝ) • a) P := by
  have hd : Polynomial.derivative^[m] (line y a P) = line y a ((drift a ^ m) P) := by
    induction m with
    | zero => simp
    | succ m ih => rw [Function.iterate_succ_apply', ih, line_deriv, pow_succ', mul_apply_eq_comp]
  simp_rw [mul_assoc, ← line_eval]
  rw [← mul_sum, weights_coeff m _ ((line_deg ..).trans h)]
  have he := Polynomial.coeff_iterate_derivative (k := m) (line y a P) 0
  rw [hd, Polynomial.coeff_zero_eq_eval_zero, line_eval, zero_smul, add_zero,
    zero_add, Nat.descFactorial_self, nsmul_eq_mul] at he
  exact he

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Two scalar tables suffice for the Wick correction of any marked
polynomial satisfying the alternating second-derivative identities. -/
theorem W_pull {P : Poly (Marks ι κ)} (h : Alternating P)
    (y : ι × κ → ℝ) {r : ℕ} (hdeg : P.totalDegree ≤ r) (hp : (pull P).totalDegree ≤ r) :
    W y (pull P) = ∑ j ∈ range (r+1), (j.factorial:ℝ)⁻¹ *
      ∑ z : Fin (r+1), (j.factorial * weights r j z) *
        ∑ t : Fin (r+1), (j.factorial * weights r j t) *
          eval (mirror y + (z.val:ℝ) • leftMark + (t.val:ℝ) • rightMark) P := by
  rw [W, heat_eq _ _ hp]
  refine sum_congr rfl fun j _ => ?_
  rw [term_pull _ h, smul_eq_C_mul, map_mul, eval_C, eval_pull,
    eval_drift _ _ _ _ ((drift_deg ..).trans hdeg)]
  simp_rw [eval_drift _ _ _ _ hdeg]

end GraphClustering.Cycle.Compute
end
