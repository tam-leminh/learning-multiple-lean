module

public import UniformTraceBase

/-! Correctness of all stored powers and coefficients, specialized to the
two series used in the cycle computation. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
namespace GraphClustering.Uniform.Trace

open Finset Matrix GraphClustering.Cycle.Compute

variable {I : Type} [Fintype I] [Ordered I] [DecidableEq I]

theorem tables_eq (half : Bool) (A : Matrix I I ℝ) (c : ℕ → ℝ)
    (h0 : c 0 = 1)
    (hs : ∀ k : ℕ, c (k+1) = (scale half / (k+1:ℝ)) *
      ∑ i ∈ range (k+1), (A^(i+1)).trace * c (k-i))
    (k : ℕ) :
    (∀ i, (tables half A k).powers i = A^(i.val+1)) ∧
    ∀ i, (tables half A k).coeff i = c i.val := by
  induction k with
  | zero =>
    constructor <;> intro i <;> fin_cases i <;> simp [tables, h0, Expr.eval]
  | succ k ih =>
    constructor
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [tables, Fin.snoc_last, product_eq, ih.1, Fin.val_last]
        rw [pow_succ A (k+1)]
      · simp only [tables, Fin.snoc_castSucc, ih.1, Fin.val_castSucc]
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [tables, Fin.snoc_last, Fin.val_last, eval_scalarExpr, ih.1, ih.2]
        rw [hs, ← Fin.sum_univ_eq_sum_range]
      · simp only [tables, Fin.snoc_castSucc, ih.2, Fin.val_castSucc]

/-- Every recurrence with the indicated multiplier and initial coefficient
one is computed by the same sequence of table updates. -/
theorem run_eq (half : Bool) (A : Matrix I I ℝ) (c : ℕ → ℝ)
    (h0 : c 0 = 1)
    (hs : ∀ k : ℕ, c (k+1) = (scale half / (k+1:ℝ)) *
      ∑ i ∈ range (k+1), (A^(i+1)).trace * c (k-i))
    (k : ℕ) : run half A k = c k :=
  (tables_eq half A c h0 hs k).2 (Fin.last k)

theorem run_numerator (A : Matrix I I ℝ) (k : ℕ) :
    run false A k = PowerSeries.coeff k (numerator A) := by
  refine run_eq false A (fun n => PowerSeries.coeff n (numerator A))
    (coeff_integrate_zero _) ?_ k
  intro n
  rw [numerator, coeff_integrate_succ, smul_eq_mul]
  simp only [scale, Bool.false_eq_true, ite_false, map_neg, coeff_traces, neg_mul, sum_neg_distrib]
  ring

theorem run_mg (K : Matrix I I ℝ) (hK : K.IsSymm) (Q : Matrix I I ℝ) (hQ : Q.IsSymm)
    (k : ℕ) : run true (product K Q) k = mg K Q k := by
  rw [product_eq]
  exact run_eq true (K*Q) (mg K Q) (mg_zero ..) (mg_trace K hK Q hQ) k

end GraphClustering.Uniform.Trace
