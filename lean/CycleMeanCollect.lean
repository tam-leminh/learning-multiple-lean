module

public import CycleMeanPair

/-! Evaluating a polynomial sum without collecting terms with equal
multiplicity vectors. Repetitions and coefficient cancellations are allowed. -/

@[expose] public section
open MvPolynomial Finset
namespace GraphClustering.Cycle
noncomputable section

variable {α β γ : Type*} [Fintype α] [Fintype γ]

/-- A finite linear functional of the coefficients may be evaluated
term by term even when the displayed sum has repeated monomials. -/
theorem sum_coeff_monomials (P : MvPolynomial β ℝ) (d : α → β →₀ ℕ) (a : α → ℝ)
    (hP : P = ∑ i, monomial (d i) (a i)) (F : (β →₀ ℕ) → ℝ) :
    (∑ u ∈ P.support, P.coeff u * F u) = ∑ i, a i * F (d i) := by
  classical
  have hs : P.support ⊆ univ.image d := by
    intro u hu
    by_contra hn
    apply MvPolynomial.mem_support_iff.mp hu
    rw [hP, MvPolynomial.coeff_sum]
    refine sum_eq_zero fun i hi => ?_
    rw [MvPolynomial.coeff_monomial]
    exact ite_eq_right fun h => hn (mem_image.mpr ⟨i, hi, h.symm⟩)
  rw [sum_subset hs (fun u _ hu => by rw [MvPolynomial.notMem_support_iff.mp hu, zero_mul])]
  simp only [hP, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single_of_mem (d i) (mem_image_of_mem _ (mem_univ i))]
  · simp
  · intro u _ hu
    simp [hu]

theorem sum_coeff_monomial_pairs (P Q : MvPolynomial β ℝ)
    (d : α → β →₀ ℕ) (a : α → ℝ) (hP : P = ∑ i, monomial (d i) (a i))
    (e : γ → β →₀ ℕ) (b : γ → ℝ) (hQ : Q = ∑ j, monomial (e j) (b j))
    (F : (β →₀ ℕ) → (β →₀ ℕ) → ℝ) :
    (∑ u ∈ P.support, ∑ v ∈ Q.support, P.coeff u * Q.coeff v * F u v) =
      ∑ i, ∑ j, a i * b j * F (d i) (e j) := by
  simp only [mul_assoc, ← Finset.mul_sum]
  rw [sum_coeff_monomials P d a hP]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_coeff_monomials Q e b hQ]

end
end GraphClustering.Cycle
