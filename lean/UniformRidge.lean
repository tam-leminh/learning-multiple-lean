module

public import CycleComputeRidge

/-! Degree elevation for a table of powers of integer linear forms.
Polynomial interpolation returns the perturbed nodes to the fixed grid. -/

@[expose] public section
noncomputable section
open Finset Matrix MvPolynomial
open scoped Classical
namespace GraphClustering.Cycle.Compute

variable {σ : Type} [Fintype σ] [DecidableEq σ] {k r : ℕ}

/-- The product interpolation basis at a specified point. -/
def basisValue (a : σ → ℝ) (z : σ → Fin (r+1)) :=
  ∏ i, ∑ j ∈ range (r+1), weights r j (z i) * (a i)^j

/-- One coefficient of the table after multiplication by x_i. -/
def advance (w : (σ → Fin (k+1)) → ℝ) (i : σ) (z : σ → Fin (k+1+1)) :=
  (∑ v, w v * ∑ t : Fin (k+1+1), weights (k+1) 1 t *
    basisValue (bump (node v) i t.val) z) / ((k:ℝ)+1)

theorem basisValue_eval (a x : σ → ℝ) (r : ℕ) :
    ∑ z : σ → Fin (r+1), basisValue a z * (node z ⬝ᵥ x)^r = (a ⬝ᵥ x)^r := by
  have hdeg := (totalDegree_pow (linForm x) r).trans
    ((Nat.mul_le_mul_left r (linForm_deg x)).trans (mul_one r).le)
  have hv := congrArg (eval a) (interp_poly _ hdeg)
  simp only [map_pow,linForm_eval,map_sum,map_mul,eval_C,dotProduct_comm x] at hv
  refine (sum_congr rfl (fun z _ => ?_)).trans hv.symm
  rw [mul_comm]
  simp only [map_prod,basisAt,map_sum,map_mul,eval_C,map_pow,eval_X,basisValue]

theorem bump_eval (k : ℕ) (a x : σ → ℝ) (i : σ) :
    (∑ z : Fin (k+1+1), weights (k+1) 1 z *
      (bump a i z.val ⬝ᵥ x)^(k+1)) = ((k:ℝ)+1)*x i*(a ⬝ᵥ x)^k := by
  have hdeg := (totalDegree_pow (linForm x) (k+1)).trans
    ((Nat.mul_le_mul_left (k+1) (linForm_deg x)).trans (mul_one (k+1)).le)
  have hv := eval_pd 1 a i _ hdeg
  simp only [Function.iterate_one,pderiv_pow,linForm_pd,Nat.add_sub_cancel,map_mul,
    map_pow,map_add,map_one,map_natCast,linForm_eval,eval_C,dotProduct_comm x,Nat.factorial_one,
    Nat.cast_one,one_mul,Nat.cast_add] at hv
  rw [← hv]
  ring

/-- Every table transformation represents multiplication by the selected variable. -/
theorem advance_eval (w : (σ → Fin (k+1)) → ℝ) (i : σ) (x : σ → ℝ) :
    ∑ z, advance w i z * (node z ⬝ᵥ x)^(k+1) =
      x i * ∑ z, w z * (node z ⬝ᵥ x)^k := by
  simp only [advance,div_mul_eq_mul_div, ← sum_div]
  apply (div_eq_iff (by positivity : (k:ℝ)+1 ≠ 0)).mpr
  simp only [sum_mul]
  rw [sum_comm,mul_sum,sum_mul]
  refine sum_congr rfl fun v _ => ?_
  simp only [mul_assoc, sum_mul, ← mul_sum]
  rw [mul_left_comm (x i) (w v)]
  congr 1
  rw [sum_comm]
  simp_rw [← mul_sum,basisValue_eval]
  rw [bump_eval]
  ring

end GraphClustering.Cycle.Compute
end
