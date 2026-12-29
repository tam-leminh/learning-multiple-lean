module

public import CycleMeanTerms
public import CycleMeanSlots
public import CycleDegrees
public import CycleLoop

/-! Pure noise pairs every position across the two traces. Distinguishing
all positions converts equal entry multiplicities into a permutation sum. -/

@[expose] public section
open MeasureTheory Matrix MvPolynomial Finset
namespace GraphClustering.Cycle
noncomputable section

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- All bijections between positions contribute, including when the lists
of labels have repetitions. -/
theorem wick_noise_permutations (P Q : MvPolynomial β ℝ) (a b : (α → β) → ℝ)
    (hP : P = ∑ w, monomial (slotDegree w) (a w))
    (hQ : Q = ∑ v, monomial (slotDegree v) (b v)) :
    (∫ z, wick P z * wick Q z ∂noise β) =
      ∑ σ : Equiv.Perm α, ∑ w, a w * b (w ∘ σ) := by
  rw [wick_noise_monomial_pairs P Q slotDegree a hP slotDegree b hQ, sum_comm
    (f := fun (σ : Equiv.Perm α) w => a w * b (w ∘ σ))]
  refine sum_congr rfl fun w _ => ?_
  simp only [← sum_perm_slotDegree, Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  rw [sum_eq_single (w ∘ σ)]
  · simp
  · intro v _ hv
    simp [Ne.symm hv]
  · simp

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {k l : ℕ} [NeZero k] [NeZero l]

theorem tracePolynomial_monomials (κ : Type*) [Fintype κ] [DecidableEq κ]
    (H : Matrix ι ι ℝ) (k : ℕ) [NeZero k] :
    tracePolynomial κ H k =
      ∑ w : Slot k → ι × κ, monomial (slotDegree w) (slotWeight H w) := by
  rw [tracePolynomial_slots]
  exact sum_congr rfl fun w _ => slotPolynomial_eq w _

/-- Any shifts and any two orders. In each term, the product over entries
counts partial matchings between the two labelled traces. -/
theorem integral_cycle_mul_slots (H G : Matrix ι ι ℝ) (Y T : Matrix ι κ ℝ) :
    (∫ z, cycle k H (noiseMatrix z + Y) * cycle l G (noiseMatrix z + T) ∂noise (ι × κ)) =
      (∑ w : Slot k → ι × κ, ∑ v : Slot l → ι × κ,
        slotWeight H w * slotWeight G v * pairingWeight (slotDegree w) (slotDegree v)
          (fun e => Y e.1 e.2) (fun e => T e.1 e.2)) / cycleScale ι κ ^ (k + l) := by
  rw [integral_cycle_mul, pairingSum_monomial_pairs _ _ _ _ (tracePolynomial_monomials κ H k)
    _ _ (tracePolynomial_monomials κ G l)]

/-- In pure noise, the exact second moment at equal orders is a sum over
all bijections. Each summand is the matrix contraction for that matching. -/
theorem integral_cycle_mul_permutations (κ : Type*) [Fintype κ] [DecidableEq κ]
    (H G : Matrix ι ι ℝ) (k : ℕ) [NeZero k] :
    (∫ z, cycle k H (noiseMatrix z) * cycle k G (noiseMatrix z) ∂noise (ι × κ)) =
      ∑ σ : Equiv.Perm (Slot k), pairContribution κ H G σ := by
  simp only [cycle, div_mul_div_comm, integral_div, pairContribution, ← Finset.sum_div]
  exact congrArg (· / (cycleScale ι κ ^ k * cycleScale ι κ ^ k))
    (wick_noise_permutations _ _ _ _ (tracePolynomial_monomials κ H k)
      (tracePolynomial_monomials κ G k))

/-- All matchings that fail to preserve at least one row or column edge. -/
abbrev IncompletePair (k : ℕ) [NeZero k] :=
  {σ : Equiv.Perm (Slot k) // ¬ ((∀ p, σ (rowMate p) = rowMate (σ p)) ∧
    (∀ p, σ (colMate p) = colMate (σ p)))}

/-- Split the exact weighted cross moment at equal orders. The first term
is precisely the order-k contribution in (56), leaving the explicit sum
over the other permutations for the remainder estimate. -/
theorem weighted_cycle_noise_decomposition (κ : Type*) [Fintype κ] [DecidableEq κ]
    [Nonempty ι] [Nonempty κ] (H : Matrix ι ι ℝ) {G : Matrix ι ι ℝ} (hG : G.IsSymm)
    (k : ℕ) [NeZero k] (a b : ℝ) :
    (a / (2*k)) * (b / (2*k)) *
      (∫ z, cycle k H (noiseMatrix z) * cycle k G (noiseMatrix z) ∂noise (ι × κ)) =
      a*b / (2*k) * (trace (H * G) / Fintype.card ι)^k +
        ∑ σ : IncompletePair k, (a / (2*k)) * (b / (2*k)) * pairContribution κ H G σ.1 := by
  rw [integral_cycle_mul_permutations, Finset.mul_sum,
    ← complete_pair_weighted_sum (κ := κ) H hG a b]
  exact (Fintype.sum_subtype_add_sum_subtype
    (fun σ : Equiv.Perm (Slot k) => (∀ p, σ (rowMate p) = rowMate (σ p)) ∧
      (∀ p, σ (colMate p) = colMate (σ p)))
    (fun σ => (a / (2*k)) * (b / (2*k)) * pairContribution κ H G σ)).symm

end
end GraphClustering.Cycle
