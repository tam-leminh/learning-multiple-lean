module
public import EmpiricalTail
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Lemma 25, restriction (lik:emp). At each degree k, U is the
difference of the observed and population upper tails of the loading. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
namespace GraphClustering.Pressure.Original

open MeasureTheory Real Finset LocalLaw PairTest

variable {ℓ n : ℕ}

/-- The weak inequality retains any atom at the specified threshold. -/
def U (P : Population ℓ) (v : Vertex n ℓ) (k : ℕ) (t : ℝ) : ℝ :=
  (n : ℝ)⁻¹ * (∑ i, if Empirical.deg v i = k ∧ t ≤ √(v.2 i) then 1 else 0) -
    ∑ a, P.η.1 a * Degree.phi (P.η.2 a) k *
      ∫ b, (if t ≤ √b then 1 else (0 : ℝ)) ∂P.b a

/-- The empirical restriction, stated using all finite partial sums
of its nonnegative series. -/
def Emp (P : Population ℓ) (v : Vertex n ℓ) (ε : ℝ) : Prop :=
  ∀ S : Finset ℕ, (∑ k ∈ S, (1 + (k : ℝ))^2 *
    (|U P v k 0| + ∫ t in Set.Ioc (0 : ℝ) (√2), |U P v k t|)) ≤ ε

end GraphClustering.Pressure.Original
end
