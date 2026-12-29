module

public import CycleDiagSplitBase
public import CycleDiagNetBase

/-! Appendix P. Separate the row and column indices of a labelled
Wick diagram, retaining the scalar contributed by every mean position. -/

@[expose] public section
noncomputable section
namespace GraphClustering.Cycle.Diag
open Finset Real

variable {M : ℕ} {τ ι κ : Type*} [Fintype τ] [DecidableEq τ]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

omit [DecidableEq τ] [Fintype ι] [Fintype κ] [DecidableEq ι] in
private theorem split_factors (A : τ → Coordinate ι κ) (k : τ → Order M)
    (x : Pts k → ι) (y : Pts k → κ) :
    (∏ i, slotWeight (A i).H (fun j => (x ⟨i,j⟩, y ⟨i,j⟩))) =
      (∏ a ∈ reps k false, (A a.1).H (x a) (x (mate k false a))) *
      ∏ a ∈ reps k true, (1 : Matrix κ κ ℝ) (y a) (y (mate k true a)) := by
  rw [prod_reps, prod_reps, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [slotWeight, ← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  rw [Matrix.one_apply]
  rfl

omit [DecidableEq ι] [DecidableEq κ] in
private theorem split_offsets (A : τ → Coordinate ι κ) (k : τ → Order M)
    (f : Pts k → Pts k) (x : Pts k → ι) (y : Pts k → κ) :
    (∏ i, ∏ j : Slot (k i).val, if f ⟨i,j⟩ = ⟨i,j⟩ then
      (A i).offset (x ⟨i,j⟩) (y ⟨i,j⟩) else 1) =
      (∏ i, (√(cycleScale ι κ * (A i).ν)) ^ fixedCount k f i) *
      ((∏ a, if f a = a then (A a.1).X (x a) else 1) *
       ∏ a, if f a = a then (A a.1).U (y a) else 1) := by
  rw [Fintype.prod_sigma, Fintype.prod_sigma, ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [fixedCount, ← prod_const, prod_filter, ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  by_cases h : f ⟨i,j⟩ = ⟨i,j⟩
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h, ite_eq_left h]
    rfl
  · simp only [ite_eq_right h, mul_one]

/-- For a fixed diagram the row indices and column indices are summed
independently. The identity matrix in the column sum enforces the cyclic
column equalities. The factor outside both sums retains the normalization
even for an empty row or column type. -/
theorem raw_eq_netSum (A : τ → Coordinate ι κ) (k : τ → Order M)
    (f : Pts k → Pts k) :
    raw A k f =
      netSum Sigma.fst (mate k false) f (reps k false) (fun i => (A i).H) (fun i => (A i).X) *
      netSum Sigma.fst (mate k true) f (reps k true)
        (fun _ => (1 : Matrix κ κ ℝ)) (fun i => (A i).U) *
      ∏ i, (√(cycleScale ι κ * (A i).ν)) ^ fixedCount k f i /
        cycleScale ι κ ^ (k i).val := by
  let e := Equiv.arrowProdEquivProdArrow (Pts k) (fun _ => ι) (fun _ => κ)
  rw [raw, ← Equiv.sum_comp e.symm, Fintype.sum_prod_type, netSum, netSum,
    sum_mul_sum, sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun y _ => ?_
  have h : (∀ a, e.symm (x,y) (f a) = e.symm (x,y) a) ↔
      (∀ a, x (f a) = x a) ∧ (∀ a, y (f a) = y a) := by
    change (∀ a, (x (f a),y (f a)) = (x a,y a)) ↔ _
    simp only [Prod.mk.injEq, forall_and]
  simp only [h]
  by_cases hx : ∀ a, x (f a) = x a
  · by_cases hy : ∀ a, y (f a) = y a
    · rw [ite_eq_left ⟨hx,hy⟩, ite_eq_left hx, ite_eq_left hy, prod_div_distrib,
        prod_mul_distrib, prod_div_distrib]
      rw [show e.symm (x,y) = fun a => (x a,y a) from rfl, split_factors A k x y,
        split_offsets A k f x y, div_eq_mul_inv, div_eq_mul_inv]
      ac_rfl
    · simp only [hy, and_false, ite_false, mul_zero, zero_mul]
  · simp only [hx, false_and, ite_false, zero_mul]

end GraphClustering.Cycle.Diag
end
