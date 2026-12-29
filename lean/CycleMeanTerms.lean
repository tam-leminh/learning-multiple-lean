module

public import CycleMeanCollect

/-! Reindex the paired coefficient formula by arbitrary labelled terms. -/

@[expose] public section
open MeasureTheory MvPolynomial Finset
namespace GraphClustering.Cycle
noncomputable section

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

theorem pairingSum_monomial_pairs (P Q : MvPolynomial β ℝ)
    (d : α → β →₀ ℕ) (a : α → ℝ) (hP : P = ∑ i, monomial (d i) (a i))
    (e : γ → β →₀ ℕ) (b : γ → ℝ) (hQ : Q = ∑ j, monomial (e j) (b j))
    (m t : β → ℝ) :
    pairingSum P Q m t = ∑ i, ∑ j, a i * b j * pairingWeight (d i) (e j) m t :=
  sum_coeff_monomial_pairs P Q d a hP e b hQ (fun u v => pairingWeight u v m t)

theorem wick_noise_monomial_pairs [DecidableEq β] (P Q : MvPolynomial β ℝ)
    (d : α → β →₀ ℕ) (a : α → ℝ) (hP : P = ∑ i, monomial (d i) (a i))
    (e : γ → β →₀ ℕ) (b : γ → ℝ) (hQ : Q = ∑ j, monomial (e j) (b j)) :
    (∫ z, wick P z * wick Q z ∂noise β) =
      ∑ i, ∑ j, a i * b j *
        (if d i = e j then (∏ x, ((d i x).factorial : ℝ)) else 0) := by
  rw [integral_wick_mul_noise]
  rw [← sum_coeff_monomial_pairs P Q d a hP e b hQ
    (fun u v => if u = v then (∏ x, ((u x).factorial : ℝ)) else 0)]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_eq_single u]
  · simp
  · intro v _ hv
    simp [Ne.symm hv]
  · intro hu
    simp [MvPolynomial.notMem_support_iff.mp hu]

end
end GraphClustering.Cycle
