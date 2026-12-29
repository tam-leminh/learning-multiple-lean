module

public import CycleMeanPaths
public import CyclePair

/-! Label every position in the cycle by its own matrix entry. Distinct
labels may carry equal entries. The column indicators enforce closure. -/

@[expose] public section
open Matrix MvPolynomial
namespace GraphClustering.Cycle
noncomputable section

variable {ι κ : Type*} {k : ℕ}

private def slotEquiv :
    (Fin k × Bool → ι × κ) ≃ (Fin k → κ) × (Fin k → ι × ι × κ) where
  toFun w := (fun i => (w (i,false)).2, fun i => ((w (i,false)).1, w (i,true)))
  invFun t p := if p.2 then (t.2 p.1).2 else ((t.2 p.1).1, t.1 p.1)
  left_inv w := by
    funext p
    rcases p with ⟨i, _|_⟩ <;> simp
  right_inv t := by
    ext i <;> simp

variable [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

private def stepWeight (H : Matrix ι ι ℝ) (a b : κ) (r : ι × ι × κ) :
    MvPolynomial (ι × κ) ℝ :=
  C (H r.1 r.2.1 * (if r.2.2 = b then (1:ℝ) else 0)) * (X r.2 * X (r.1, a))

omit [DecidableEq ι] in
private theorem stepWeight_sum (H : Matrix ι ι ℝ) (a b : κ) :
    ((entries ι κ)ᵀ * (H.map (C (σ := ι × κ)) * entries ι κ)) a b =
      ∑ r, stepWeight H a b r := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.mul_apply, Finset.mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single (b : κ)]
  · simp [stepWeight, entries]
    ring
  · intro c _ hcb
    simp [stepWeight, hcb]
  · simp

/-- Each of the 2k positions contributes its own variable. Assignments of
the same variable to several positions produce powers in the polynomial. -/
theorem tracePolynomial_slots (κ : Type*) [Fintype κ] [DecidableEq κ] (H : Matrix ι ι ℝ)
    (k : ℕ) [NeZero k] :
    tracePolynomial κ H k =
      ∑ w : Slot k → ι × κ, C (slotWeight H w) * ∏ p, X (w p) := by
  rw [tracePolynomial, trace_mul_pow_comm_of_ne_zero _ _ (NeZero.ne k), trace_paths,
    ← Equiv.sum_comp (slotEquiv (k := k) (ι := ι) (κ := κ)).symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [stepWeight_sum]
  rw [Fintype.prod_sum (κ := fun _ => ι × ι × κ) (fun i => stepWeight H (t i) (t (i+1)))]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [slotWeight, map_prod, Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fintype.prod_bool]
  rfl

end
end GraphClustering.Cycle
