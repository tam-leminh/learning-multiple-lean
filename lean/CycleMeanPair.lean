module

public import CycleMean

/-! Appendix P, Step 1. Two corrected polynomials under the same noise.
Each entry contributes independently, including when either multiplicity is zero. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Matrix
namespace GraphClustering.Cycle
noncomputable section

variable {σ : Type*} [Fintype σ]

private def pairTerm (d f : σ →₀ ℕ) (a b : ℝ) (m t z : σ → ℝ) : ℝ :=
  a * b * ∏ e, He (d e) (z e + m e) * He (f e) (z e + t e)

private theorem wick_mul (P Q : MvPolynomial σ ℝ) (m t z : σ → ℝ) :
    wick P (z + m) * wick Q (z + t) =
      ∑ d ∈ P.support, ∑ f ∈ Q.support, pairTerm d f (P.coeff d) (Q.coeff f) m t z := by
  rw [wick, wick, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [pairTerm, Finset.prod_mul_distrib, Pi.add_apply]
  ring

private theorem integrable_pairTerm (d f : σ →₀ ℕ) (a b : ℝ) (m t : σ → ℝ) :
    Integrable (pairTerm d f a b m t) (noise σ) :=
  (Integrable.fintype_prod
    (f := fun e x => He (d e) (x + m e) * He (f e) (x + t e))
    (μ := fun _ => gaussianReal 0 1)
    (fun e => integrable_He_mul_He_shift (d e) (f e) (m e) (t e))).const_mul (a * b)

theorem integrable_wick_mul (P Q : MvPolynomial σ ℝ) (m t : σ → ℝ) :
    Integrable (fun z => wick P (z + m) * wick Q (z + t)) (noise σ) := by
  simp only [wick_mul]
  exact integrable_finsetSum _ fun d _ => integrable_finsetSum _ fun f _ =>
    integrable_pairTerm d f _ _ m t

private theorem integral_pair_expand (P Q : MvPolynomial σ ℝ) (m t : σ → ℝ) :
    (∫ z, wick P (z + m) * wick Q (z + t) ∂noise σ) =
      ∑ d ∈ P.support, ∑ f ∈ Q.support, P.coeff d * Q.coeff f *
        ∏ e, ∫ x, He (d e) (x + m e) * He (f e) (x + t e) ∂gaussianReal 0 1 := by
  simp only [wick_mul]
  rw [integral_finsetSum P.support (fun d _ => integrable_finsetSum Q.support
    (fun f _ => integrable_pairTerm d f (P.coeff d) (Q.coeff f) m t))]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [integral_finsetSum Q.support
    (fun f _ => integrable_pairTerm d f (P.coeff d) (Q.coeff f) m t)]
  refine Finset.sum_congr rfl fun f _ => ?_
  unfold pairTerm
  rw [integral_const_mul, noise, integral_fintype_prod_eq_prod (E := fun _ => ℝ)
    (fun e x => He (d e) (x + m e) * He (f e) (x + t e))]

/-- In pure noise, the two entry multiplicity vectors must agree. Their
coordinate factorials count the bijections matching each entry across traces. -/
theorem integral_wick_mul_noise (P Q : MvPolynomial σ ℝ) :
    (∫ z, wick P z * wick Q z ∂noise σ) =
      ∑ d ∈ P.support, P.coeff d * Q.coeff d * ∏ e, ((d e).factorial : ℝ) := by
  classical
  have h := integral_pair_expand P Q 0 0
  simp only [add_zero, Pi.zero_apply, integral_He_mul_He] at h
  rw [h]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_eq_single d]
  · simp
  · intro f _ hfd
    have hex : ∃ e, d e ≠ f e := by
      by_contra! he
      exact hfd (Finsupp.ext he).symm
    obtain ⟨e, he⟩ := hex
    rw [Finset.prod_eq_zero (Finset.mem_univ e) (ite_eq_right he), mul_zero]
  · intro hd
    have hz : Q.coeff d = 0 := by simpa [MvPolynomial.mem_support_iff] using hd
    simp [hz]

/-- Pair some positions of the first trace to positions of the second.
For each distinct entry e, the j pairs contribute a choice of j positions
followed by an injection into the matching positions of the other trace.
All remaining positions contribute their respective means. -/
def pairingWeight (d f : σ →₀ ℕ) (m t : σ → ℝ) : ℝ :=
  ∏ e, ∑ j ∈ Finset.range (d e + 1),
    ((d e).choose j : ℝ) * ((f e).descFactorial j : ℝ) * m e ^ (d e - j) * t e ^ (f e - j)

def pairingSum (P Q : MvPolynomial σ ℝ) (m t : σ → ℝ) : ℝ :=
  ∑ d ∈ P.support, ∑ f ∈ Q.support, P.coeff d * Q.coeff f * pairingWeight d f m t

theorem integral_wick_mul (P Q : MvPolynomial σ ℝ) (m t : σ → ℝ) :
    (∫ z, wick P (z + m) * wick Q (z + t) ∂noise σ) = pairingSum P Q m t := by
  rw [integral_pair_expand]
  simp only [integral_He_mul_He_shift, pairingSum, pairingWeight]

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]

theorem integrable_cycle_mul (k l : ℕ) (H G : Matrix ι ι ℝ) (Y T : Matrix ι κ ℝ) :
    Integrable (fun z => cycle k H (noiseMatrix z + Y) * cycle l G (noiseMatrix z + T))
      (noise (ι × κ)) := by
  simp only [cycle, div_mul_div_comm]
  exact (integrable_wick_mul (tracePolynomial κ H k) (tracePolynomial κ G l)
    (fun e => Y e.1 e.2) (fun e => T e.1 e.2)).div_const _

/-- Exact joint second moment for arbitrary shifts, weights and orders under
one noise replicate. This sum retains every pairing, including incomplete ones. -/
theorem integral_cycle_mul (k l : ℕ) (H G : Matrix ι ι ℝ) (Y T : Matrix ι κ ℝ) :
    (∫ z, cycle k H (noiseMatrix z + Y) * cycle l G (noiseMatrix z + T) ∂noise (ι × κ)) =
      pairingSum (tracePolynomial κ H k) (tracePolynomial κ G l)
        (fun e => Y e.1 e.2) (fun e => T e.1 e.2) / cycleScale ι κ ^ (k + l) := by
  simp only [cycle, div_mul_div_comm, integral_div, pow_add]
  exact congrArg (· / (cycleScale ι κ ^ k * cycleScale ι κ ^ l))
    (integral_wick_mul (tracePolynomial κ H k) (tracePolynomial κ G l)
      (fun e => Y e.1 e.2) (fun e => T e.1 e.2))

theorem integral_cycle_mul_noise (κ : Type*) [Fintype κ] (k l : ℕ) (H G : Matrix ι ι ℝ) :
    (∫ z, cycle k H (noiseMatrix z) * cycle l G (noiseMatrix z) ∂noise (ι × κ)) =
      (∑ d ∈ (tracePolynomial κ H k).support,
        (tracePolynomial κ H k).coeff d * (tracePolynomial κ G l).coeff d *
          ∏ e, ((d e).factorial : ℝ)) / cycleScale ι κ ^ (k + l) := by
  simp only [cycle, div_mul_div_comm, integral_div, pow_add]
  exact congrArg (· / (cycleScale ι κ ^ k * cycleScale ι κ ^ l))
    (integral_wick_mul_noise (tracePolynomial κ H k) (tracePolynomial κ G l))

end
end GraphClustering.Cycle
