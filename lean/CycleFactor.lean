module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-! Appendix P, Step 2 of Lean Lemma 22. Loop and path factors after matching
noise positions. The matrices are multiplied in their traversal order. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section

open Matrix Finset Real
namespace GraphClustering.Cycle

variable {ι : Type*} [Fintype ι]

private def froSq (A : Matrix ι ι ℝ) : ℝ := (Aᵀ * A).trace

private theorem froSq_eq (A : Matrix ι ι ℝ) : froSq A = ∑ j, ∑ i, A i j ^ 2 := by
  simp only [froSq, trace, diag_apply, Matrix.mul_apply, transpose_apply, sq]

private theorem froSq_nonneg (A : Matrix ι ι ℝ) : 0 ≤ froSq A := by
  rw [froSq_eq]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

private theorem vec_nonneg (x : ι → ℝ) : 0 ≤ x ⬝ᵥ x :=
  sum_nonneg fun _ _ => mul_self_nonneg _

private theorem vec_cs (x y : ι → ℝ) :
    (x ⬝ᵥ y)^2 ≤ (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
  simpa only [dotProduct, sq] using sum_mul_sq_le_sq_mul_sq univ x y

private theorem trace_cs (A B : Matrix ι ι ℝ) : (A * B).trace^2 ≤ froSq A * froSq B := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun z : ι × ι => A z.1 z.2) (fun z => B z.2 z.1)
  simp only [Fintype.sum_prod_type] at h
  rw [froSq_eq, froSq_eq, sum_comm (f := fun j i => A i j ^ 2)]
  simpa only [trace, diag_apply, Matrix.mul_apply] using h

private theorem form_cs (A : Matrix ι ι ℝ) (x : ι → ℝ) :
    (x ⬝ᵥ (A *ᵥ x))^2 ≤ froSq A * (x ⬝ᵥ x)^2 := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun z : ι × ι => A z.2 z.1)
    (fun z => x z.2 * x z.1)
  simp only [Fintype.sum_prod_type, mul_pow, ← sum_mul, ← mul_sum] at h
  rw [dot_mulVec_eq_sum_sum, froSq_eq, dotProduct, sq (∑ i, x i * x i)]
  simpa only [sq, mul_comm, mul_assoc, mul_left_comm] using h

/-- Column paths pair two unit directions. The estimate also applies
to directions with norm below one, including zero. -/
theorem column_path_bound {x y : ι → ℝ}
    (hx : Real.sqrt (x ⬝ᵥ x) ≤ 1) (hy : Real.sqrt (y ⬝ᵥ y) ≤ 1) :
    |x ⬝ᵥ y| ≤ 1 := by
  apply abs_le_of_sq_le_sq _ zero_le_one
  have hx' := (Real.sqrt_le_iff.mp hx).2
  have hy' := (Real.sqrt_le_iff.mp hy).2
  rw [one_pow] at hx' hy' ⊢
  exact (vec_cs x y).trans ((mul_le_of_le_one_right (vec_nonneg x) hy').trans hx')

variable [DecidableEq ι]

private theorem froSq_symm {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    froSq A = trace (A^2) := by rw [froSq, hA.eq, sq]

/-- A row loop of length two costs at most n. -/
theorem short_row_loop {A B : Matrix ι ι ℝ} (hA : A.IsSymm) (hB : B.IsSymm)
    (ha : (A^2).trace = Fintype.card ι) (hb : (B^2).trace = Fintype.card ι) :
    |(A * B).trace| ≤ Fintype.card ι := by
  refine abs_le_of_sq_le_sq ((trace_cs A B).trans_eq ?_) (by positivity)
  rw [froSq_symm hA, froSq_symm hB, ha, hb, sq]

/-- The fourth trace bound controls the Euclidean operator norm.
The right side records its square. -/
theorem row_operator_bound {A : Matrix ι ι ℝ} (hA : A.IsSymm) {T : ℝ}
    (h4 : (A^4).trace ≤ T) (x : ι → ℝ) :
    (A *ᵥ x) ⬝ᵥ (A *ᵥ x) ≤ Real.sqrt T * (x ⬝ᵥ x) := by
  have h := (froSq_symm (hA.pow 2)).le
  rw [← pow_mul] at h
  have ht : froSq (A^2) ≤ T := h.trans h4
  have hT := (froSq_nonneg _).trans ht
  have he : (A *ᵥ x) ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ ((A^2) *ᵥ x) := by
    rw [sq, ← mulVec_mulVec, dotProduct_mulVec x, ← mulVec_transpose, hA.eq]
  rw [he]
  refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (mul_nonneg (sqrt_nonneg _) (vec_nonneg _)))
  rw [mul_pow, Real.sq_sqrt hT]
  exact (form_cs (A^2) x).trans (mul_le_mul_of_nonneg_right ht (sq_nonneg _))

/-- The Frobenius norm squared of a product of two factors is controlled
by the common fourth trace bound, with no commutativity hypothesis. -/
private theorem froSq_pair {A B : Matrix ι ι ℝ} (hA : A.IsSymm) (hB : B.IsSymm)
    {T : ℝ} (ha : (A^4).trace ≤ T) (hb : (B^4).trace ≤ T) :
    froSq (A * B) ≤ T := by
  have h₁ : froSq (A^2) ≤ T := by rw [froSq_symm (hA.pow 2), ← pow_mul]; exact ha
  have h₂ : froSq (B^2) ≤ T := by rw [froSq_symm (hB.pow 2), ← pow_mul]; exact hb
  have hT := (froSq_nonneg _).trans h₁
  have he : froSq (A * B) = trace (A^2 * B^2) := by
    rw [froSq, transpose_mul, hA.eq, hB.eq, Matrix.mul_assoc,
      trace_mul_comm B, sq, sq]
    simp only [Matrix.mul_assoc]
  rw [he]
  refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ hT)
  rw [sq T]
  exact (trace_cs _ _).trans (mul_le_mul h₁ h₂ (froSq_nonneg _) hT)

private theorem froSq_append {A : Matrix ι ι ℝ} (hA : A.IsSymm) {T : ℝ}
    (ha : (A^4).trace ≤ T) (X : Matrix ι ι ℝ) :
    froSq (X * A) ≤ Real.sqrt T * froSq X := by
  have ht (B : Matrix ι ι ℝ) : froSq B = froSq Bᵀ := by
    rw [froSq, froSq, transpose_transpose, trace_mul_comm]
  rw [ht (X*A), transpose_mul, hA.eq, ht X, froSq_eq, froSq_eq, mul_sum]
  refine sum_le_sum fun j _ => ?_
  simpa only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.row_apply, sq] using
    row_operator_bound hA ha (fun i => Xᵀ i j)

private theorem froSq_ordered {T : ℝ} (H : List (Matrix ι ι ℝ))
    (hH : ∀ A ∈ H, A.IsSymm ∧ (A^4).trace ≤ T) (X : Matrix ι ι ℝ) :
    froSq (X * H.prod) ≤ (Real.sqrt T)^H.length * froSq X := by
  induction H generalizing X with
  | nil => simp
  | cons A H ih =>
    obtain ⟨hA, ha⟩ := hH A (by simp)
    rw [List.prod_cons, ← Matrix.mul_assoc, List.length_cons, pow_succ,
      mul_assoc ((Real.sqrt T)^H.length)]
    exact (ih (fun B hb => hH B (List.mem_cons_of_mem A hb)) (X*A)).trans
      (mul_le_mul_of_nonneg_left (froSq_append hA ha X) (by positivity))

private theorem vec_ordered {T : ℝ} (H : List (Matrix ι ι ℝ))
    (hH : ∀ A ∈ H, A.IsSymm ∧ (A^4).trace ≤ T) (x : ι → ℝ) :
    (H.prod *ᵥ x) ⬝ᵥ (H.prod *ᵥ x) ≤ (Real.sqrt T)^H.length * (x ⬝ᵥ x) := by
  induction H with
  | nil => simp
  | cons A H ih =>
    obtain ⟨hA, ha⟩ := hH A (by simp)
    rw [List.prod_cons, ← mulVec_mulVec, List.length_cons, pow_succ', mul_assoc]
    exact (row_operator_bound hA ha _).trans
      (mul_le_mul_of_nonneg_left (ih (fun B hb => hH B (List.mem_cons_of_mem A hb)))
        (sqrt_nonneg _))

private theorem fourthRoot_sq {C n : ℝ} (hC : 0 ≤ C) (hn : 0 ≤ n) :
    (C ^ (1/4:ℝ) * n ^ (1/4:ℝ))^2 = Real.sqrt (C*n) := by
  rw [← Real.mul_rpow hC hn, ← Real.rpow_mul_natCast (by positivity), Real.sqrt_eq_rpow]
  congr 1
  norm_num

/-- An arbitrary ordered row loop of length 3 + H.length. The first
two matrices are grouped together, then the third and the tail. -/
theorem row_loop_bound {A B D : Matrix ι ι ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hA : A.IsSymm) (hB : B.IsSymm) (hD : D.IsSymm)
    (ha : (A^4).trace ≤ C * Fintype.card ι) (hb : (B^4).trace ≤ C * Fintype.card ι)
    (hd : (D^2).trace = Fintype.card ι)
    (H : List (Matrix ι ι ℝ)) (hH : ∀ J ∈ H, J.IsSymm ∧ (J^4).trace ≤ C * Fintype.card ι) :
    |(A * B * D * H.prod).trace| ≤ Real.sqrt C * Fintype.card ι *
      (C^(1/4:ℝ) * (Fintype.card ι : ℝ)^(1/4:ℝ))^H.length := by
  rw [Matrix.mul_assoc (A*B)]
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  refine (trace_cs _ _).trans ?_
  refine (mul_le_mul (froSq_pair hA hB ha hb) (froSq_ordered H hH D)
    (froSq_nonneg _) (by positivity)).trans_eq ?_
  rw [froSq_symm hD, hd, mul_pow _ _ 2, mul_pow _ _ 2, Real.sq_sqrt hC,
    ← pow_mul, mul_comm H.length, pow_mul, fourthRoot_sq hC (Nat.cast_nonneg _)]
  ring

/-- A row path of length 2 + H.length. Each endpoint sees its own
outer matrix, so only the internal factors cost a fourth root. -/
theorem row_path_bound {A B : Matrix ι ι ℝ} {x y : ι → ℝ} {C L : ℝ}
    (hC : 0 ≤ C) (hA : A.IsSymm)
    (hx : Real.sqrt ((A *ᵥ x) ⬝ᵥ (A *ᵥ x)) ≤ C * L)
    (hy : Real.sqrt ((B *ᵥ y) ⬝ᵥ (B *ᵥ y)) ≤ C * L)
    (H : List (Matrix ι ι ℝ)) (hH : ∀ J ∈ H, J.IsSymm ∧ (J^4).trace ≤ C * Fintype.card ι) :
    |x ⬝ᵥ ((A * H.prod * B) *ᵥ y)| ≤ (C * L)^2 *
      (C^(1/4:ℝ) * (Fintype.card ι : ℝ)^(1/4:ℝ))^H.length := by
  rw [Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hA.eq,
    ← mulVec_mulVec]
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  refine (vec_cs _ _).trans ?_
  have hr := (vec_ordered H hH (B *ᵥ y)).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mp hy).2 (by positivity))
  refine (mul_le_mul (Real.sqrt_le_iff.mp hx).2 hr (vec_nonneg _) (sq_nonneg _)).trans_eq ?_
  rw [mul_pow ((C * L)^2) _ 2, ← pow_mul (C^(1/4:ℝ) * _), mul_comm H.length, pow_mul,
    fourthRoot_sq hC (Nat.cast_nonneg _)]
  ring

/-- Short row and column loops alternate within a matched string. If the
dimension ratio and its reciprocal are bounded by K², at most one
unpaired dimension costs the extra factor K. -/
theorem matched_string_scale {n p K : ℝ} (hn : 0 ≤ n) (hp : 0 ≤ p) (hK : 1 ≤ K)
    (hnp : n ≤ K^2 * p) (hpn : p ≤ K^2 * n)
    {u v : ℕ} (hu : u ≤ v + 1) (hv : v ≤ u + 1) :
    n^u * p^v ≤ K * (Real.sqrt (n*p))^(u+v) := by
  have hK' := zero_le_one.trans hK
  have hbal (d : ℕ) : n^d * p^d = (Real.sqrt (n*p))^(d+d) := by
    rw [← mul_pow, ← two_mul, pow_mul, Real.sq_sqrt (mul_nonneg hn hp)]
  have hleft : n ≤ K * Real.sqrt (n*p) := by
    refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (by positivity))
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hn hp)]
    linarith only [mul_le_mul_of_nonneg_right hnp hn]
  have hright : p ≤ K * Real.sqrt (n*p) := by
    refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (by positivity))
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hn hp)]
    linarith only [mul_le_mul_of_nonneg_right hpn hp]
  rcases lt_trichotomy u v with h | h | h
  · rw [show v = u+1 by omega, pow_succ, ← mul_assoc, hbal, ← add_assoc, pow_succ]
    exact (mul_le_mul_of_nonneg_left hright (by positivity)).trans_eq (by ring)
  · rw [h, hbal]
    exact le_mul_of_one_le_left (by positivity) hK
  · rw [show u = v+1 by omega, pow_succ', mul_assoc, hbal,
      show v + 1 + v = v + v + 1 by omega, pow_succ]
    exact (mul_le_mul_of_nonneg_right hleft (by positivity)).trans_eq (by ring)

/-- The exponent identity from (61) to (62) after cancelling N^(Q-P)
against N^Q. The ratio n/N is absorbed once for each pair of strings. -/
theorem excess_power_bound {n N K : ℝ} (hn : 0 < n) (hN : 0 < N) (hK : n ≤ K * N)
    {P Q R l e : ℕ} (hQ : P ≤ Q) (he : 2*P = R+3*l+e) :
    N^(Q-P) * n^l * (n^(1/4:ℝ))^e / N^Q ≤
      K^P * n^(-((P:ℝ)+R)/3 - (e:ℝ)/12) := by
  have he' : (2:ℝ)*P = R + 3*(l:ℝ) + e := by exact_mod_cast he
  have hratio := pow_le_pow_left₀ (by positivity) (div_le_iff₀ hN |>.mpr hK) P
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hratio
    (by positivity : 0 ≤ n^(-((P:ℝ)+R)/3 - (e:ℝ)/12)))
  have hpow : n^l * (n^(1/4:ℝ))^e = n^P * n^(-((P:ℝ)+R)/3 - (e:ℝ)/12) := by
    rw [← Real.rpow_mul_natCast hn.le, ← Real.rpow_natCast n l, ← Real.rpow_natCast n P,
      ← Real.rpow_add hn, ← Real.rpow_add hn]
    congr 1
    linarith only [he']
  rw [mul_assoc, hpow, div_pow, ← Nat.sub_add_cancel hQ, pow_add]
  rw [show Q-P+P-P = Q-P by omega]
  field_simp

end GraphClustering.Cycle
end
