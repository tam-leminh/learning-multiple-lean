module

public import CycleComputeQuad
public import Mathlib.RingTheory.PowerSeries.Basic

/-! Lemma 31. Formal generating series, using the Euler derivative t d/dt. Coefficients are obtained by a triangular trace recurrence. -/

@[expose] public section
noncomputable section
open Finset Matrix PowerSeries
open scoped Classical
namespace GraphClustering.Cycle.Compute

variable {R : Type} [CommRing R]


def euler (F : PowerSeries R) : PowerSeries R := mk fun n => n * coeff n F

@[simp]
theorem coeff_euler (n : ℕ) (F : PowerSeries R) : coeff n (euler F) = n * coeff n F :=
  coeff_mk ..

theorem euler_mul (F G : PowerSeries R) : euler (F*G) = euler F * G + F * euler G := by
  apply PowerSeries.ext
  intro n
  simp only [coeff_euler, map_add, coeff_mul, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  rw [← mem_antidiagonal.mp hp, Nat.cast_add]
  ring

@[simp]
theorem euler_one : euler (1 : PowerSeries R) = 0 := by
  apply PowerSeries.ext
  intro n
  cases n <;> simp [coeff_one]

theorem coeff_mul_range (F G : PowerSeries R) (n : ℕ) :
    coeff n (F * G) = ∑ i ∈ range (n+1), coeff i F * coeff (n-i) G := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

theorem coeff_mul_congr (F : PowerSeries R) {G H : PowerSeries R} {n : ℕ}
    (h : ∀ i ≤ n, coeff i G = coeff i H) : coeff n (F*G) = coeff n (F*H) := by
  rw [coeff_mul_range, coeff_mul_range]
  exact sum_congr rfl fun i _ => by rw [h _ (Nat.sub_le ..)]

theorem ode_unique [IsDomain R] [CharZero R] (A B : PowerSeries R)
    {F G : PowerSeries R} (h₀ : coeff 0 F = coeff 0 G)
    (hF : euler F = X * (A*F+B)) (hG : euler G = X * (A*G+B)) : F = G := by
  apply PowerSeries.ext
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => exact h₀
    | succ n =>
      apply mul_left_cancel₀ (show ((n+1:ℕ):R) ≠ 0 from Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
      rw [← coeff_euler, ← coeff_euler, hF, hG, coeff_succ_X_mul, coeff_succ_X_mul,
        map_add, map_add, coeff_mul_congr A (fun i hi => ih i (Nat.lt_succ_of_le hi))]

variable [Algebra ℝ R]

/-- Coefficient k of the solution of tF'=tAF, F(0)=1. -/
def integrateCoeff (A : PowerSeries R) : ℕ → R
  | 0 => 1
  | n+1 => ((n:ℝ)+1)⁻¹ • ∑ i ∈ range (n+1), coeff i A * integrateCoeff A (n-i)
termination_by n => n
decreasing_by omega

def integrate (A : PowerSeries R) : PowerSeries R := mk (integrateCoeff A)

@[simp]
theorem coeff_integrate_zero (A : PowerSeries R) : coeff 0 (integrate A) = 1 := by
  rw [integrate, coeff_mk, integrateCoeff]

theorem coeff_integrate_succ (A : PowerSeries R) (n : ℕ) :
    coeff (n+1) (integrate A) =
      ((n:ℝ)+1)⁻¹ • ∑ i ∈ range (n+1), coeff i A * coeff (n-i) (integrate A) := by
  simp only [integrate, coeff_mk]
  rw [integrateCoeff]

theorem euler_integrate (A : PowerSeries R) : euler (integrate A) = X * (A * integrate A) := by
  apply PowerSeries.ext
  rintro (_|n)
  · rw [coeff_euler, Nat.cast_zero, zero_mul, coeff_zero_X_mul]
  rw [coeff_euler, coeff_integrate_succ, coeff_succ_X_mul, coeff_mul_range,
    Algebra.smul_def, ← mul_assoc, ← map_natCast (algebraMap ℝ R), ← map_mul,
    Nat.cast_add, Nat.cast_one, mul_inv_cancel₀ (by positivity : (n:ℝ)+1 ≠ 0), map_one, one_mul]

theorem integrate_mul_neg [IsDomain R] [CharZero R] (A : PowerSeries R) :
    integrate (-A) * integrate A = 1 := by
  refine ode_unique 0 0 ?_ ?_ ?_
  · simp [coeff_mul_range]
  · rw [euler_mul, euler_integrate, euler_integrate]
    ring
  · simp

/-- The logarithmic derivative of the reciprocal block determinant. -/
def traces {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι R) : PowerSeries R :=
  mk fun n => trace (A^(n+1))

omit [Algebra ℝ R] in
@[simp]
theorem coeff_traces {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι R) (n : ℕ) :
    coeff n (traces A) = trace (A^(n+1)) := coeff_mk ..

def numerator {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι R) : PowerSeries R :=
  integrate (-traces A)

def reciprocal {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι R) : PowerSeries R :=
  integrate (traces A)

/-- Coefficient form of the logarithmic derivative identity. -/
theorem generating [IsDomain R] [CharZero R] {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι R) (n : ℕ) :
    ∑ i ∈ range (n+2), (i : R) * coeff i (numerator A) * coeff (n+1-i) (reciprocal A)
      = -trace (A^(n+1)) := by
  have h : euler (numerator A) * reciprocal A = -(X * traces A) := by
    rw [numerator, reciprocal, euler_integrate, ← mul_assoc, mul_assoc,
      mul_assoc, integrate_mul_neg]
    ring
  have hx := congrArg (coeff (n+1)) h
  rw [coeff_mul_range, map_neg, coeff_succ_X_mul, coeff_traces] at hx
  simpa only [coeff_euler] using hx

theorem map_integrate {S : Type} [CommRing S] [Algebra ℝ S]
    (φ : R →ₐ[ℝ] S) (A : PowerSeries R) :
    PowerSeries.map φ.toRingHom (integrate A) =
      integrate (PowerSeries.map φ.toRingHom A) := by
  apply PowerSeries.ext
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rw [coeff_map, coeff_integrate_zero, coeff_integrate_zero, map_one]
    | succ n =>
      rw [coeff_map, coeff_integrate_succ, coeff_integrate_succ, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, map_smul, map_sum]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      simp only [AlgHom.toRingHom_eq_coe] at ih
      rw [map_mul, coeff_map, ← ih _ (show n-i < n+1 by omega), coeff_map]
      rfl

omit [Algebra ℝ R] in
theorem map_traces {S : Type} [CommRing S] {ι : Type} [Fintype ι] [DecidableEq ι]
    (φ : R →+* S) (A : Matrix ι ι R) :
    PowerSeries.map φ (traces A) = traces (A.map φ) := by
  apply PowerSeries.ext
  intro n
  rw [coeff_map, coeff_traces, coeff_traces, AddMonoidHom.map_trace, Matrix.map_pow]

theorem map_numerator {S : Type} [CommRing S] [Algebra ℝ S]
    {ι : Type} [Fintype ι] [DecidableEq ι] (φ : R →ₐ[ℝ] S) (A : Matrix ι ι R) (n : ℕ) :
    φ (coeff n (numerator A)) = coeff n (numerator (A.map φ)) := by
  change φ.toRingHom _ = _
  rw [← coeff_map, numerator, map_integrate, map_neg, map_traces]
  rfl

theorem map_reciprocal {S : Type} [CommRing S] [Algebra ℝ S]
    {ι : Type} [Fintype ι] [DecidableEq ι] (φ : R →ₐ[ℝ] S) (A : Matrix ι ι R) (n : ℕ) :
    φ (coeff n (reciprocal A)) = coeff n (reciprocal (A.map φ)) := by
  change φ.toRingHom _ = _
  rw [← coeff_map, reciprocal, map_integrate, map_traces]
  rfl

end GraphClustering.Cycle.Compute
end
