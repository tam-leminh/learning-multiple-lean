module

public import CycleIBPLinear
public import CycleMeanJoint

/-! Appendix P, (56). The comparison Gaussian is a linear image of
independent normal variables indexed by replicate, order and matrix entries.
Tensor powers give the required covariance even if it is singular. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Matrix Finset

namespace GraphClustering.Cycle

variable {ι κ I R : Type*} [Fintype ι]

abbrev comparisonIndex (ι R : Type*) (M : ℕ) :=
  R × (Σ k : ↥(Icc 3 M), Fin k.val → ι × ι)

def tensorEntry (A : Coordinate ι κ) (p : ι × ι) : ℝ :=
  A.H p.1 p.2 / Real.sqrt (Fintype.card ι)

def tensorRow (A : Coordinate ι κ) (k : ℕ) (v : Fin k → ι × ι) : ℝ :=
  A.c k / Real.sqrt (2 * k) * ∏ h, tensorEntry A (v h)

private theorem tensorEntry_inner (A B : Coordinate ι κ) :
    (∑ p, tensorEntry A p * tensorEntry B p) =
      trace (A.H * B.H) / Fintype.card ι := by
  rw [Fintype.sum_prod_type, Matrix.trace, sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [diag_apply, Matrix.mul_apply, sum_div]
  refine sum_congr rfl fun j _ => ?_
  rw [tensorEntry, tensorEntry, div_mul_div_comm, Real.mul_self_sqrt (by positivity),
    B.symm.apply i j]

private theorem tensorRow_inner (A B : Coordinate ι κ) (k : ℕ) :
    (∑ v, tensorRow A k v * tensorRow B k v) =
      A.c k * B.c k / (2*k) * (trace (A.H * B.H) / Fintype.card ι)^k := by
  have h : (∑ v : Fin k → ι × ι, ∏ j, tensorEntry A (v j) * tensorEntry B (v j)) =
      (trace (A.H * B.H) / Fintype.card ι)^k := by
    rw [← Fintype.prod_sum (κ := fun _ => ι × ι)
      (fun _ : Fin k => fun p => tensorEntry A p * tensorEntry B p),
      tensorEntry_inner, prod_const, card_univ, Fintype.card_fin]
  rw [← h, mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [tensorRow, tensorRow, mul_mul_mul_comm, div_mul_div_comm,
    Real.mul_self_sqrt (by positivity), prod_mul_distrib]

variable [Fintype R] [DecidableEq R]

/-- One row of the comparison matrix, supported on the chosen replicate. -/
def comparisonRow (M : ℕ) (A : I → Coordinate ι κ) (s : I → R)
    (i : I) (p : comparisonIndex ι R M) : ℝ :=
  if p.1 = s i then tensorRow (A i) p.2.1.val p.2.2 else 0

/-- Centered Gaussian vector for all requested score coordinates. -/
def comparisonGaussian (M : ℕ) (A : I → Coordinate ι κ) (s : I → R)
    (z : comparisonIndex ι R M → ℝ) (i : I) : ℝ :=
  ∑ p, comparisonRow M A s i p * z p

theorem measurable_comparisonGaussian (M : ℕ) (A : I → Coordinate ι κ) (s : I → R) :
    Measurable (comparisonGaussian M A s) :=
  measurable_linear_noise (comparisonRow M A s)

theorem integrable_comparisonGaussian (M : ℕ) (A : I → Coordinate ι κ) (s : I → R) (i : I) :
    Integrable (fun z => comparisonGaussian M A s z i) (noise (comparisonIndex ι R M)) :=
  integrable_linear_noise (comparisonRow M A s) i

theorem comparisonRow_inner (M : ℕ) (A : I → Coordinate ι κ) (s : I → R)
    (i j : I) :
    (∑ p, comparisonRow M A s i p * comparisonRow M A s j p) =
      if s i = s j then Coordinate.comparison M (A i) (A j) else 0 := by
  rw [Fintype.sum_prod_type, sum_eq_single (s i)]
  · by_cases hs : s i = s j
    · simp only [comparisonRow, ite_eq_left hs, ite_true]
      rw [Fintype.sum_sigma, Coordinate.comparison, comparisonCov]
      conv_rhs => rw [← sum_attach]
      refine sum_congr rfl fun k _ => ?_
      exact tensorRow_inner (A i) (A j) k.val
    · simp [comparisonRow, hs]
  · intro r _ hr
    simp [comparisonRow, hr]
  · simp

variable [Fintype I] [DecidableEq I]

theorem stein_comparisonGaussian (M : ℕ) (A : I → Coordinate ι κ) (s : I → R) :
    SteinIdentity (noise (comparisonIndex ι R M)) (comparisonGaussian M A s)
      (fun i j _ => if s i = s j then Coordinate.comparison M (A i) (A j) else 0) := by
  have h := stein_linear (comparisonRow M A s)
  simp only [comparisonRow_inner] at h
  exact h

end GraphClustering.Cycle
end
