module

public import CycleComputeSeries

/-! Lemma 31. Degree bounds for polynomial-valued matrix recurrences. -/

@[expose] public section
noncomputable section
open Finset Matrix PowerSeries
open scoped Classical
namespace GraphClustering.Cycle.Compute

variable {σ α : Type} [Fintype α] [DecidableEq α]


theorem linear_pow_deg (A : Matrix α α (Poly σ))
    (hA : ∀ i j, (A i j).totalDegree ≤ 1) (n : ℕ) (i j : α) :
    ((A^n) i j).totalDegree ≤ n := by
  induction n generalizing j with
  | zero => by_cases h : i = j <;> simp [h]
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact MvPolynomial.totalDegree_finsetSum_le fun l _ =>
      (MvPolynomial.totalDegree_mul ..).trans (Nat.add_le_add (ih _) (hA ..))

theorem linear_trace_deg (A : Matrix α α (Poly σ))
    (hA : ∀ i j, (A i j).totalDegree ≤ 1) (n : ℕ) :
    (coeff n (traces A)).totalDegree ≤ n+1 := by
  rw [coeff_traces, trace]
  exact MvPolynomial.totalDegree_finsetSum_le fun i _ => linear_pow_deg _ hA _ i i

theorem integrate_deg (A : PowerSeries (Poly σ))
    (hA : ∀ n, (coeff n A).totalDegree ≤ n+1) (n : ℕ) :
    (coeff n (integrate A)).totalDegree ≤ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rw [coeff_integrate_zero, MvPolynomial.totalDegree_one]
    | succ n =>
      rw [coeff_integrate_succ]
      refine (MvPolynomial.totalDegree_smul_le ..).trans
        (MvPolynomial.totalDegree_finsetSum_le fun i hi => (MvPolynomial.totalDegree_mul ..).trans ?_)
      exact (Nat.add_le_add (hA i) (ih (n-i) (by omega))).trans (by simp at hi; omega)

theorem numerator_deg (A : Matrix α α (Poly σ))
    (hA : ∀ i j, (A i j).totalDegree ≤ 1) (n : ℕ) :
    (coeff n (numerator A)).totalDegree ≤ n := by
  refine integrate_deg _ (fun j => ?_) _
  rw [map_neg, ← neg_one_smul ℝ]
  exact (MvPolynomial.totalDegree_smul_le ..).trans (linear_trace_deg A hA j)

theorem reciprocal_deg (A : Matrix α α (Poly σ))
    (hA : ∀ i j, (A i j).totalDegree ≤ 1) (n : ℕ) :
    (coeff n (reciprocal A)).totalDegree ≤ n :=
  integrate_deg _ (linear_trace_deg A hA) n

end GraphClustering.Cycle.Compute
end
