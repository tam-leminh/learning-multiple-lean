module

public import CycleComputeHeat
public import Mathlib.LinearAlgebra.Vandermonde

/-! Lemma 31. A fixed table of constants for extracting differential coefficients from polynomial values. -/

@[expose] public section
noncomputable section
open Finset Matrix MvPolynomial
open scoped Classical
namespace GraphClustering.Cycle.Compute



/-- Inverse Vandermonde weights on the integer nodes from 0 through r. -/
def weights (r m : ℕ) (z : Fin (r+1)) : ℝ :=
  if h : m < r+1 then (vandermonde (fun i : Fin (r+1) => (i.val : ℝ)))⁻¹ ⟨m,h⟩ z
  else 0

theorem weights_moment (r m j : ℕ) (hj : j ≤ r) :
    ∑ z : Fin (r+1), weights r m z * (z.val : ℝ) ^ j = if m = j then 1 else 0 := by
  by_cases hm : m < r+1
  · let f := fun i : Fin (r+1) => (i.val : ℝ)
    have h : Function.Injective f := fun i k hik => Fin.ext (Nat.cast_injective hik)
    have he := (vandermonde f).nonsing_inv_mul
      (isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr h))
    simpa only [weights, hm, ↓reduceDIte, Matrix.mul_apply, vandermonde_apply, f,
      Matrix.one_apply, Fin.mk.injEq] using
      congrArg (fun A : Matrix (Fin (r+1)) (Fin (r+1)) ℝ => A ⟨m,hm⟩ ⟨j,by omega⟩) he
  · simp [weights, hm, show m ≠ j by omega]

theorem weights_coeff {r : ℕ} (m : ℕ) (P : Polynomial ℝ) (h : P.natDegree ≤ r) :
    ∑ z : Fin (r+1), weights r m z * P.eval (z.val : ℝ) = P.coeff m := by
  have he (x : ℝ) : P.eval x = ∑ j ∈ range (r+1), P.coeff j * x ^ j := by
    simpa only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X] using
        congrArg (Polynomial.eval x) (P.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le h))
  simp only [he, mul_sum, mul_left_comm (weights _ _ _) (P.coeff _)]
  rw [sum_comm]
  simp_rw [← mul_sum]
  refine sum_eq_single m (fun j hj hjm => ?_) (fun hm => ?_) |>.trans ?_
  · rw [weights_moment r m j (by simp at hj; omega), ite_eq_right (Ne.symm hjm), mul_zero]
  · simp at hm
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
  · by_cases hm : m ≤ r
    · rw [weights_moment r m m hm, ite_eq_left rfl, mul_one]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]

variable {σ : Type} [DecidableEq σ]

def bump (y : σ → ℝ) (i : σ) (z : ℝ) (j : σ) : ℝ :=
  y j + if j = i then z else 0

def ray (y : σ → ℝ) (i : σ) : Poly σ →+* Polynomial ℝ :=
  eval₂Hom Polynomial.C (fun j => Polynomial.C (y j) + if j = i then Polynomial.X else 0)

theorem ray_X (y : σ → ℝ) (i j : σ) :
    ray y i (X j) = Polynomial.C (y j) + if j = i then Polynomial.X else 0 := by
  simp [ray]

theorem ray_eval (y : σ → ℝ) (i : σ) (z : ℝ) (P : Poly σ) :
    (ray y i P).eval z = eval (bump y i z) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [ray]
  | add _ _ ha hb => simp [ha,hb]
  | mul_X _ j h => by_cases hj : j = i <;> simp [ray_X, h, bump, hj]

theorem ray_deriv (y : σ → ℝ) (i : σ) (P : Poly σ) :
    Polynomial.derivative (ray y i P) = ray y i (pderiv i P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [ray]
  | add _ _ ha hb => simp [ha,hb]
  | mul_X _ j h =>
    by_cases hj : j = i <;> simp [ray_X, h, Polynomial.derivative_mul, hj] <;> ring

theorem ray_deg (y : σ → ℝ) (i : σ) (P : Poly σ) :
    (ray y i P).natDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum, map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro d hd
  unfold ray
  rw [eval₂Hom_monomial, Finsupp.prod]
  refine (Polynomial.natDegree_C_mul_le ..).trans ((Polynomial.natDegree_prod_le ..).trans ?_)
  refine le_trans ?_ (le_totalDegree hd)
  apply sum_le_sum
  intro j _
  refine Polynomial.natDegree_pow_le.trans ?_
  by_cases h : j = i
  · simp [h]
  · simp [h]

omit [DecidableEq σ] in
theorem pd_iter_deg (i : σ) (m : ℕ) (P : Poly σ) :
    ((pderiv i)^[m] P).totalDegree ≤ P.totalDegree := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact (pd_deg i _).trans ((Nat.sub_le ..).trans ih)

theorem eval_pd {r : ℕ} (m : ℕ) (y : σ → ℝ) (i : σ) (P : Poly σ)
    (h : P.totalDegree ≤ r) :
    eval y ((pderiv i)^[m] P) = ∑ z : Fin (r+1), (m.factorial * weights r m z) *
        eval (bump y i z.val) P := by
  have hd : Polynomial.derivative^[m] (ray y i P) = ray y i ((pderiv i)^[m] P) := by
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', ih, ray_deriv, Function.iterate_succ_apply']
  have hz : bump y i 0 = y := by ext j; simp [bump]
  simp_rw [mul_assoc, ← ray_eval]
  rw [← mul_sum, weights_coeff m _ ((ray_deg ..).trans h)]
  have he := Polynomial.coeff_iterate_derivative (k := m) (ray y i P) 0
  rw [hd, Polynomial.coeff_zero_eq_eval_zero, ray_eval, hz, zero_add,
    Nat.descFactorial_self, nsmul_eq_mul] at he
  exact he

variable [Fintype σ]

omit [DecidableEq σ] in
theorem term_deg (K : Matrix σ σ ℝ) (j : ℕ) (P : Poly σ) :
    (term K j P).totalDegree ≤ P.totalDegree := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [term_succ]
    exact (totalDegree_smul_le ..).trans ((lap_deg ..).trans ((Nat.sub_le ..).trans ih))

omit [DecidableEq σ] in
theorem term_comm (K : Matrix σ σ ℝ) (j : ℕ) (i : σ) (m : ℕ) (P : Poly σ) :
    term K j ((pderiv i)^[m] P) = (pderiv i)^[m] (term K j P) := by
  have hh : Function.Commute (pderiv i) (term K j) := by
    intro Q
    induction j with
    | zero => simp
    | succ j ih => rw [term_succ, term_succ, Derivation.map_smul, lap_comm, ih]
  exact (hh.iterate_left m P).symm

theorem W_pd {r : ℕ} (m : ℕ) (y : σ → ℝ) (i : σ) (P : Poly σ)
    (h : P.totalDegree ≤ r) :
    W y ((pderiv i)^[m] P) = ∑ z : Fin (r+1), (m.factorial * weights r m z) *
        W (bump y i z.val) P := by
  simp only [W, heat_eq _ _ ((pd_iter_deg i m P).trans h), term_comm,
    heat_eq _ _ h, mul_sum]
  rw [sum_comm (s := univ)]
  exact sum_congr rfl fun j _ => eval_pd m y i _ ((term_deg ..).trans h)

def node {r : ℕ} (z : σ → Fin (r+1)) (i : σ) : ℝ := (z i).val

def basisAt (i : σ) {r : ℕ} (z : Fin (r+1)) : Poly σ :=
  ∑ j ∈ range (r+1), C (weights r j z) * X i ^ j

omit [DecidableEq σ] [Fintype σ] in
theorem basisAt_pow (i : σ) {r m : ℕ} (hm : m ≤ r) :
    ∑ z : Fin (r+1), C ((z.val : ℝ) ^ m) * basisAt i z = X i ^ m := by
  simp only [basisAt, mul_sum, ← mul_assoc, ← map_mul]
  rw [sum_comm]
  simp_rw [← sum_mul, ← map_sum, mul_comm ((Nat.cast _ : ℝ) ^ _), weights_moment r _ m hm]
  simp [ite_mul, hm]

/-- Interpolation here is an identity of polynomials. -/
theorem interp_poly {r : ℕ} (P : Poly σ) (h : P.totalDegree ≤ r) :
    P = ∑ z : σ → Fin (r+1), C (eval (node z) P) * ∏ i, basisAt i (z i) := by
  conv_lhs => rw [P.as_sum]
  simp only [eval_eq', map_sum, sum_mul]
  rw [sum_comm (s := univ)]
  refine sum_congr rfl fun d hd => ?_
  rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp)]
  have hm (i : σ) : d i ≤ r := degreeOf_le_iff.mp ((degreeOf_le_totalDegree P i).trans h) d hd
  have he (i : σ) : (X i : Poly σ) ^ d i =
      ∑ z : Fin (r+1), C ((z.val : ℝ) ^ d i) * basisAt i z := (basisAt_pow i (hm i)).symm
  simp_rw [he]
  rw [Fintype.prod_sum, mul_sum]
  exact sum_congr rfl fun z _ => by rw [prod_mul_distrib, map_mul, map_prod, mul_assoc]; rfl

theorem poly_ext {P Q : Poly σ} (h : ∀ x : σ → ℝ, eval x P = eval x Q) : P = Q := by
  rw [interp_poly P (le_max_left P.totalDegree Q.totalDegree)]
  simp_rw [h]
  exact (interp_poly Q (le_max_right ..)).symm

/-- A finite quadrature formula used only in the proof of identities. Its grid
is not evaluated by the algorithm. -/
theorem quadrature (L : Poly σ →ₗ[ℝ] ℝ) (r : ℕ) :
    ∃ w : (σ → Fin (r+1)) → ℝ, ∀ P : Poly σ, P.totalDegree ≤ r →
      L P = ∑ z : σ → Fin (r+1), w z * eval (node z) P := by
  refine ⟨fun z => L (∏ i, basisAt i (z i)), fun P h => ?_⟩
  conv_lhs => rw [interp_poly P h, map_sum]
  exact sum_congr rfl fun z _ => by rw [← smul_eq_C_mul, map_smul, smul_eq_mul, mul_comm]

end GraphClustering.Cycle.Compute
end
