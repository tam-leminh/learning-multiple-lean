module

public import CycleComputeResolvent

/-! Lemma 31. Formal logarithmic differentiation of the numerator. The second derivative is alternating in its two marked columns. -/

@[expose] public section
noncomputable section
open Finset Matrix PowerSeries
open scoped Classical
namespace GraphClustering.Cycle.Compute

variable {σ : Type}


/-- Differentiate the coefficients in an entry variable, leaving t unchanged. -/
def dp (i : σ) (F : PowerSeries (Poly σ)) : PowerSeries (Poly σ) :=
  mk fun n => MvPolynomial.pderiv i (coeff n F)

@[simp]
theorem coeff_dp (i : σ) (F : PowerSeries (Poly σ)) (n : ℕ) :
    coeff n (dp i F) = MvPolynomial.pderiv i (coeff n F) := coeff_mk ..

theorem dp_mul (i : σ) (F G : PowerSeries (Poly σ)) :
    dp i (F * G) = dp i F * G + F * dp i G := by
  apply PowerSeries.ext
  intro n
  simp only [coeff_dp, coeff_mul, map_sum, MvPolynomial.pderiv_mul, sum_add_distrib, map_add]

@[simp]
theorem dp_neg (i : σ) (F : PowerSeries (Poly σ)) : dp i (-F) = -dp i F := by
  apply PowerSeries.ext
  intro n
  simp only [coeff_dp, map_neg]

theorem dp_X_mul (i : σ) (F : PowerSeries (Poly σ)) : dp i (X * F) = X * dp i F := by
  apply PowerSeries.ext
  rintro (_|n) <;> simp only [coeff_dp, coeff_zero_X_mul, coeff_succ_X_mul, map_zero]

theorem dp_euler (i : σ) (F : PowerSeries (Poly σ)) : dp i (euler F) = euler (dp i F) := by
  apply PowerSeries.ext
  intro n
  rw [coeff_dp, coeff_euler, coeff_euler, coeff_dp, ← nsmul_eq_mul, ← nsmul_eq_mul, map_nsmul]

variable {α : Type} [Fintype α] [DecidableEq α]

def resolvent (L : Matrix α α ℝ) (i j : α) : PowerSeries (Poly (α × α)) :=
  mk fun n => (marked L ^ n * lifted L) i j

@[simp]
theorem coeff_resolvent (L : Matrix α α ℝ) (i j : α) (n : ℕ) :
    coeff n (resolvent L i j) = (marked L ^ n * lifted L) i j := coeff_mk ..

theorem dp_resolvent (L : Matrix α α ℝ) (i j a b : α) :
    dp (a,b) (resolvent L i j) = X * (resolvent L i a * resolvent L b j) := by
  apply PowerSeries.ext
  rintro (_|n)
  · simp only [coeff_dp, coeff_resolvent, coeff_zero_X_mul, pow_zero, Matrix.one_mul,
      lifted, Matrix.map_apply, MvPolynomial.pderiv_C]
  rw [coeff_succ_X_mul]
  simp only [coeff_dp, coeff_resolvent, marked_pow_pd, coeff_mul_range]

theorem dp_traces (L : Matrix α α ℝ) (a b : α) :
    euler (X * resolvent L b a) = X * dp (a,b) (traces (marked L)) := by
  apply PowerSeries.ext
  rintro (_|n)
  · rw [coeff_euler, Nat.cast_zero, zero_mul, coeff_zero_X_mul]
  rw [coeff_euler, coeff_succ_X_mul, coeff_succ_X_mul, coeff_dp, coeff_traces,
    coeff_resolvent, marked_trace_pd]

theorem euler_neg {R : Type} [CommRing R] (F : PowerSeries R) : euler (-F) = -euler F := by
  apply PowerSeries.ext
  intro n
  simp only [coeff_euler, map_neg, mul_neg]

/-- The marked numerator is the solution of a scalar ODE, so Jacobi's
formula follows without any division by a matrix determinant. -/
theorem dp_numerator (L : Matrix α α ℝ) (a b : α) :
    dp (a,b) (numerator (marked L)) =
      -((X * resolvent L b a) * numerator (marked L)) := by
  unfold numerator
  let T := traces (marked L)
  let F := integrate (-T)
  let : CharZero (Poly (α × α)) := ⟨fun m n h => Nat.cast_injective (R := ℝ) (by
    simpa using congrArg (MvPolynomial.eval (0 : α × α → ℝ)) h)⟩
  refine ode_unique (-T) (-(dp (a,b) T * F)) ?_ ?_ ?_
  · rw [coeff_dp, coeff_integrate_zero, MvPolynomial.pderiv_one, map_neg,
      mul_assoc, coeff_zero_X_mul, neg_zero]
  · rw [← dp_euler, euler_integrate, dp_X_mul, dp_mul, dp_neg]
    change X * (-dp (a,b) T * F + -T * dp (a,b) F) = _
    rw [neg_mul, add_comm]
  · rw [euler_neg, euler_mul, dp_traces, euler_integrate]
    unfold F T
    ring

theorem dp_dp_numerator (L : Matrix α α ℝ) (a b c d : α) :
    dp (a,b) (dp (c,d) (numerator (marked L))) =
      X^2 * ((resolvent L b a * resolvent L d c - resolvent L b c * resolvent L d a) *
        numerator (marked L)) := by
  rw [dp_numerator, dp_neg, dp_mul, dp_X_mul, dp_resolvent, dp_numerator]
  ring

def Alternating (P : Poly (α × α)) : Prop :=
  ∀ a b c d : α, MvPolynomial.pderiv (a,b) (MvPolynomial.pderiv (c,d) P) =
    -MvPolynomial.pderiv (a,d) (MvPolynomial.pderiv (c,b) P)

theorem numerator_alt (L : Matrix α α ℝ) (n : ℕ) :
    Alternating (coeff n (numerator (marked L))) := by
  intro a b c d
  rw [← coeff_dp, ← coeff_dp, ← coeff_dp, ← coeff_dp, dp_dp_numerator, dp_dp_numerator,
    ← map_neg]
  apply congrArg
  ring

end GraphClustering.Cycle.Compute
end
