module

public import CycleHermite
public import CycleMeanTrace
public import Mathlib.MeasureTheory.Integral.Pi

/-! Appendix P, Lean Lemma 22(i). The first moment of the corrected trace under the
product Gaussian law, holding the matrix and the two signal vectors fixed. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Matrix
namespace GraphClustering.Cycle
noncomputable section

variable {σ : Type*} [Fintype σ]

/-- Independent standard Gaussian noise indexed by the distinct entries. -/
def noise (σ : Type*) [Fintype σ] : Measure (σ → ℝ) :=
  Measure.pi fun _ => gaussianReal 0 1

/-- Replace each power by one Hermite polynomial of its full multiplicity.
This includes repeated visits to the same entry within a trace monomial. -/
def wick (P : MvPolynomial σ ℝ) (y : σ → ℝ) : ℝ :=
  ∑ d ∈ P.support, P.coeff d * ∏ e, He (d e) (y e)

private theorem integrable_term (d : σ →₀ ℕ) (a : ℝ) (m : σ → ℝ) :
    Integrable (fun z => a * ∏ e, He (d e) (z e + m e)) (noise σ) :=
  (Integrable.fintype_prod (f := fun e x => He (d e) (x + m e))
    (μ := fun _ => gaussianReal 0 1) (fun e => integrable_He_shift (d e) (m e))).const_mul a

theorem integrable_wick (P : MvPolynomial σ ℝ) (m : σ → ℝ) :
    Integrable (fun z => wick P (z + m)) (noise σ) := by
  unfold wick
  exact integrable_finsetSum _ fun d _ => integrable_term d _ m

/-- Wick correction recovers the polynomial at the shift, for any polynomial
in finitely many independent entries. -/
theorem integral_wick (P : MvPolynomial σ ℝ) (m : σ → ℝ) :
    (∫ z, wick P (z + m) ∂noise σ) = MvPolynomial.eval m P := by
  unfold wick
  simp only [Pi.add_apply]
  rw [integral_finsetSum P.support (fun d _ => integrable_term d (P.coeff d) m),
    MvPolynomial.eval_eq']
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [integral_const_mul, noise,
    integral_fintype_prod_eq_prod (E := fun _ => ℝ) (fun e x => He (d e) (x + m e))]
  simp only [integral_He_shift]

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]

/-- The normalising constant N = √(np). -/
def cycleScale (ι κ : Type*) [Fintype ι] [Fintype κ] : ℝ :=
  Real.sqrt ((Fintype.card ι : ℝ) * Fintype.card κ)

/-- The matrix whose entries are the coordinates of the product sample. -/
def noiseMatrix (z : ι × κ → ℝ) : Matrix ι κ ℝ := Matrix.of fun i j => z (i, j)

/-- The corrected cycle C_k in Appendix P. -/
def cycle (k : ℕ) (H : Matrix ι ι ℝ) (Y : Matrix ι κ ℝ) : ℝ :=
  wick (tracePolynomial κ H k) (fun e => Y e.1 e.2) / cycleScale ι κ ^ k

theorem integrable_cycle (k : ℕ) (H : Matrix ι ι ℝ) (Y : Matrix ι κ ℝ) :
    Integrable (fun z => cycle k H (noiseMatrix z + Y)) (noise (ι × κ)) :=
  (integrable_wick (tracePolynomial κ H k) (fun e => Y e.1 e.2)).div_const _

theorem integral_cycle (k : ℕ) (H : Matrix ι ι ℝ) (Y : Matrix ι κ ℝ) :
    (∫ z, cycle k H (noiseMatrix z + Y) ∂noise (ι × κ)) =
      trace ((H * Y * Yᵀ) ^ k) / cycleScale ι κ ^ k := by
  unfold cycle
  rw [integral_div, ← eval_tracePolynomial]
  exact congrArg (· / cycleScale ι κ ^ k)
    (integral_wick (tracePolynomial κ H k) (fun e => Y e.1 e.2))

/-- The exact mean in Lemma 22(i). The proof only needs positive dimensions,
nonnegative strength and positive order. Symmetry and moment bounds on H
are unnecessary for this identity. -/
theorem cycle_mean [Nonempty ι] [Nonempty κ] (H : Matrix ι ι ℝ) {ν : ℝ} (hν : 0 ≤ ν)
    (X : ι → ℝ) (U : κ → ℝ) {k : ℕ} (hk : 0 < k) :
    (∫ z, cycle k H (noiseMatrix z + shift (cycleScale ι κ) ν X U) ∂noise (ι × κ)) =
      signal H ν X U ^ k := by
  have hN : 0 < cycleScale ι κ := by
    unfold cycleScale
    positivity
  rw [integral_cycle, normalized_trace_shift H hN hν X U hk]

end
end GraphClustering.Cycle
