module

public import CycleMeanPair
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! Two pure-noise cycles of different orders are orthogonal. -/

@[expose] public section
open MeasureTheory Matrix MvPolynomial
namespace GraphClustering.Cycle
noncomputable section

variable {ι κ σ : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private theorem homogeneous_mul {τ : Type*} (A : Matrix τ ι (MvPolynomial σ ℝ))
    (B : Matrix ι κ (MvPolynomial σ ℝ)) {a b : ℕ}
    (hA : ∀ i j, (A i j).IsHomogeneous a) (hB : ∀ i j, (B i j).IsHomogeneous b) (i : τ) (j : κ) :
    ((A * B) i j).IsHomogeneous (a + b) := by
  rw [Matrix.mul_apply]
  exact IsHomogeneous.sum _ _ _ fun r _ => (hA i r).mul (hB r j)

private theorem homogeneous_pow (A : Matrix ι ι (MvPolynomial σ ℝ)) {a : ℕ}
    (hA : ∀ i j, (A i j).IsHomogeneous a) (k : ℕ) (i j : ι) :
    ((A ^ k) i j).IsHomogeneous (a * k) := by
  induction k generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply, mul_zero]
    split
    · exact isHomogeneous_one σ ℝ
    · exact isHomogeneous_zero σ ℝ 0
  | succ k ih =>
    rw [pow_succ, Nat.mul_succ]
    exact homogeneous_mul _ _ ih hA i j

/-- Every monomial in a trace of order k has total degree 2k. -/
theorem homogeneous_tracePolynomial (κ : Type*) [Fintype κ] (k : ℕ) (H : Matrix ι ι ℝ) :
    (tracePolynomial κ H k).IsHomogeneous (2 * k) := by
  have hY (i : ι) (j : κ) : ((entries ι κ) i j).IsHomogeneous 1 :=
    isHomogeneous_X ℝ (i, j)
  have hH (i j : ι) : ((H.map (C (σ := ι × κ))) i j).IsHomogeneous 0 :=
    isHomogeneous_C (ι × κ) (H i j)
  have hB := homogeneous_mul _ _ hH hY
  have hA := homogeneous_mul _ (entries ι κ)ᵀ hB (fun i j => hY j i)
  rw [tracePolynomial, Matrix.trace]
  exact IsHomogeneous.sum _ _ _ fun i _ => homogeneous_pow _ hA k i i

theorem integral_cycle_mul_noise_of_ne (κ : Type*) [Fintype κ] {k l : ℕ}
    (hkl : k ≠ l) (H G : Matrix ι ι ℝ) :
    (∫ z, cycle k H (noiseMatrix z) * cycle l G (noiseMatrix z) ∂noise (ι × κ)) = 0 := by
  rw [integral_cycle_mul_noise]
  apply (div_eq_zero_iff).mpr
  left
  apply Finset.sum_eq_zero
  intro d hd
  have he := homogeneous_tracePolynomial κ k H (MvPolynomial.mem_support_iff.mp hd)
  have hzero : (tracePolynomial κ G l).coeff d = 0 := by
    by_contra hn
    have hf := homogeneous_tracePolynomial κ l G hn
    omega
  rw [hzero, mul_zero, zero_mul]

end
end GraphClustering.Cycle
