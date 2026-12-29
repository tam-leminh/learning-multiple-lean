module

public import CycleComputeRidge

/-! Lemma 31. Quadratic forms and their generating coefficients. -/

@[expose] public section
noncomputable section
open Finset Matrix MvPolynomial
open scoped Classical
namespace GraphClustering.Cycle.Compute

variable {σ : Type} [Fintype σ]


/-- The real quadratic form used as an exponential argument. -/
def quad (Q : Matrix σ σ ℝ) (x : σ → ℝ) : ℝ := (x ⬝ᵥ Q *ᵥ x) / 2

def quadPoly (Q : Matrix σ σ ℝ) : Poly σ :=
  C (2:ℝ)⁻¹ * ∑ i, X i * linForm (Q i)

theorem quadPoly_eval (Q : Matrix σ σ ℝ) (x : σ → ℝ) :
    eval x (quadPoly Q) = quad Q x := by
  simp only [quadPoly, map_mul, map_sum, eval_C, eval_X, linForm_eval,
    quad, Matrix.mulVec, dotProduct]
  ring

theorem quadPoly_deg (Q : Matrix σ σ ℝ) : (quadPoly Q).totalDegree ≤ 2 := by
  unfold quadPoly
  refine (totalDegree_mul ..).trans ?_
  rw [totalDegree_C, zero_add]
  exact totalDegree_finsetSum_le fun i _ => (totalDegree_mul ..).trans
    (Nat.add_le_add (totalDegree_X i).le (linForm_deg _))

theorem quadPoly_pd (Q : Matrix σ σ ℝ) (hQ : Q.IsSymm) (i : σ) :
    pderiv i (quadPoly Q) = linForm (Q i) := by
  have hh (j : σ) : Q j i = Q i j := hQ.apply i j
  simp only [quadPoly, pderiv_C, zero_mul, zero_add, map_sum, pderiv_mul, linForm_pd, pderiv_X,
    Pi.single_apply, mul_ite, mul_one, mul_zero, sum_add_distrib, sum_ite_eq',
    mem_univ, ite_true, hh, mul_comm (X _)]
  have he (P : Poly σ) : C (2:ℝ)⁻¹ * (P + P) = P := by
    rw [mul_add, ← add_mul, ← map_add, show (2:ℝ)⁻¹ + 2⁻¹ = 1 by norm_num, map_one, one_mul]
  exact he _

/-- The two copies of row/column vectors in the reciprocal calculation. -/
abbrev PairSpace (ι κ : Type) := Bool × (ι ⊕ κ)

/-- One coordinate for the signal plus the eight Gram matrix entries. -/
abbrev Feature := Option (Bool × Bool × Bool)

def pairEntry {ι κ : Type} (x : PairSpace ι κ → ℝ) (e : ι × κ) : ℝ :=
  ∑ a : Bool, x (a,.inl e.1) * x (a,.inr e.2)

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def block (H : Matrix ι ι ℝ) (Y : Matrix ι κ ℝ) : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ :=
  Matrix.fromBlocks 0 (H * Y) Yᵀ 0

def features (Y : Matrix ι κ ℝ) (x : PairSpace ι κ → ℝ) : Feature → ℝ
  | none => pairEntry x ⬝ᵥ (fun e => Y e.1 e.2)
  | some (false,a,b) => ∑ i, x (a,.inl i) * x (b,.inl i)
  | some (true,a,b) => ∑ j, x (a,.inr j) * x (b,.inr j)

def featureSq (f : Feature → ℝ) : ℝ :=
  ∑ a : Bool, ∑ b : Bool, f (some (false,a,b)) * f (some (true,a,b))

/-- Coefficients of the formal exponential of tP. -/
def ep (P : Poly σ) (j : ℕ) : Poly σ := C (j.factorial : ℝ)⁻¹ * P^j

omit [Fintype σ] in
@[simp]
theorem ep_zero (P : Poly σ) : ep P 0 = 1 := by simp [ep]

omit [Fintype σ] in
theorem ep_succ (P : Poly σ) (j : ℕ) :
    ((j:ℝ)+1) • ep P (j+1) = P * ep P j := by
  rw [ep, ep, smul_eq_C_mul, ← mul_assoc, ← map_mul, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ']
  rw [show ((j:ℝ)+1) * (((j:ℝ)+1) * j.factorial)⁻¹ = (j.factorial:ℝ)⁻¹ by field_simp]
  ring

omit [Fintype σ] in
theorem ep_pd (P : Poly σ) (i : σ) (j : ℕ) :
    pderiv i (ep P (j+1)) = pderiv i P * ep P j := by
  rw [ep, ep, pderiv_C_mul, pderiv_pow, Nat.add_sub_cancel, ← map_natCast C,
    ← mul_assoc, ← mul_assoc, ← map_mul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one, show (((j:ℝ)+1) * j.factorial)⁻¹ * ((j:ℝ)+1) = (j.factorial:ℝ)⁻¹ by field_simp]
  ring

omit [Fintype σ] in
theorem ep_deg (P : Poly σ) (j : ℕ) : (ep P j).totalDegree ≤ j * P.totalDegree := by
  refine (totalDegree_mul ..).trans ?_
  rw [totalDegree_C, zero_add]
  exact totalDegree_pow .. 

end GraphClustering.Cycle.Compute
end
