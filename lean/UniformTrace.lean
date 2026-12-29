module

public import UniformTraceRec

/-! Polynomial cost of the finite table program. Integer literals, input
reads and scalar divisions are charged in the expression cost. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
namespace GraphClustering.Uniform.Trace

open Finset

def productWork (I : Type) [Fintype I] [Ordered I] :=
  ∑ i : I, ∑ j : I, (matrixExpr i j).cost

/-- Initializing the moment series forms the product KQ. Initializing the
determinant series reads the supplied matrix. Both initialize coefficient
zero to one. Each later stage computes one product and one scalar. -/
def work (I : Type) [Fintype I] [Ordered I] (half : Bool) (k : ℕ) :=
  (if half then productWork I else (Fintype.card I)^2) + (Expr.one : Expr Empty).cost +
  ∑ j ∈ range k, (productWork I + (scalarExpr I half j).cost)

def bound (d k : ℕ) := (k+1)*(d^2*(4*d+1)+(k+1)*(2*d+5)+k+10)

theorem productWork_le (I : Type) [Fintype I] [Ordered I] :
    productWork I ≤ (Fintype.card I)^2*(4*Fintype.card I+1) := by
  unfold productWork
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => cost_matrixExpr i j).trans_eq ?_
  simp only [sum_const, card_univ, smul_eq_mul]
  ring

theorem work_le (I : Type) [Fintype I] [Ordered I] (half : Bool) (k : ℕ) :
    work I half k ≤ bound (Fintype.card I) k := by
  let d := Fintype.card I
  let C := d^2*(4*d+1)+(k+1)*(2*d+5)+k+10
  have hm : productWork I ≤ d^2*(4*d+1) := productWork_le I
  have h0 : (if half then productWork I else d^2) + 1 ≤ C := by
    have : d^2 ≤ d^2*(4*d+1) := Nat.le_mul_of_pos_right _ (by omega)
    unfold C
    split <;> omega
  have hs (j : ℕ) (hj : j ∈ range k) : productWork I + (scalarExpr I half j).cost ≤ C := by
    have hj' := mem_range.mp hj
    have hp : (scalarExpr I half j).cost ≤ (j+1)*(2*d+4)+j+10 :=
      cost_scalarExpr I half j
    have : (j+1)*(2*d+4) ≤ (k+1)*(2*d+5) := Nat.mul_le_mul (by omega) (by omega)
    unfold C
    omega
  change (if half then productWork I else d^2) + 1 +
    ∑ j ∈ range k, (productWork I + (scalarExpr I half j).cost) ≤ (k+1)*C
  refine (Nat.add_le_add h0 (sum_le_sum hs)).trans_eq ?_
  rw [sum_const, card_range, smul_eq_mul, Nat.succ_mul, add_comm]

/-- The same exponent as the original matrix recurrence estimate suffices
when both dimensions and truncation order are bounded by B. -/
theorem bound_le {B d k : ℕ} (hB : 10 ≤ B) (hd : d ≤ B) (hk : k ≤ B) :
    bound d k ≤ B^6 := by
  have hprod : d^2*(4*d+1) ≤ 5*B^3 := by
    refine (Nat.mul_le_mul (Nat.pow_le_pow_left hd 2)
      (show 4*d+1 ≤ 5*B by omega)).trans_eq ?_
    ring
  have htri : (k+1)*(2*d+5) ≤ 6*B^3 := by
    refine (Nat.mul_le_mul (show k+1 ≤ 2*B by omega)
      (show 2*d+5 ≤ 3*B by omega)).trans ?_
    rw [show 2*B*(3*B) = 6*B^2 by ring]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide))
  have hpow : B ≤ B^3 := Nat.le_self_pow (by decide) _
  have hstep : d^2*(4*d+1)+(k+1)*(2*d+5)+k+10 ≤ 13*B^3 := by omega
  unfold bound
  refine (Nat.mul_le_mul (show k+1 ≤ 2*B by omega) hstep).trans ?_
  rw [show 2*B*(13*B^3) = B^4*26 by ring, show B^6 = B^4*B^2 by ring]
  exact Nat.mul_le_mul_left _ (by nlinarith)

end GraphClustering.Uniform.Trace
