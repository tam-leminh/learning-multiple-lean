module

public import CycleMultiMoment

/-! At second order, the regrouping hypothesis reduces to the specific
finite residual in the two-trace calculation. For a centered score minus
its pure-noise counterpart the complete-pair contribution cancels. -/

@[expose] public section
open MeasureTheory Finset
namespace GraphClustering.Cycle.Multi
noncomputable section

variable {I R ι κ ρ : Type*} [Fintype I] [Fintype R] [DecidableEq R]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [Nonempty ι] [Nonempty κ]
  {A : I → Coordinate ι κ} {s : I → R} {b : I → ℝ} {D : ResidualTerms ρ}
  {M : ℕ} {K J L : ℝ}

/-- The quadratic case of the general Wick sum. -/
theorem wickSum_two (M : ℕ) (A : I → Coordinate ι κ) (s : I → R) (b : I → ℝ) :
    wickSum 2 M A s b false = comparisonVar M A s b +
      replicateForm s b (fun i j => Coordinate.remainder M (A i) (A j)) := by
  have he := (even_power 1 M A s b false).symm
  simp only [jointScore, centeredScore, Bool.false_eq_true, ite_false, sub_zero,
    Nat.mul_one] at he
  exact he.trans (joint_score_second_moment M A s b)

theorem regroup_two (hd : ResidualBounds D (Fintype.card ι) M 2 2 K J L)
    (hsum : replicateForm s b (fun i j => Coordinate.remainder M (A i) (A j)) =
      signedResidualSum D M) : Regroup 1 M A s b D := by
  rw [Regroup, Nat.mul_one, wickSum_two, hsum]
  have he (q : ℝ) : paired q 1 = q := by norm_num [paired, Nat.doubleFactorial]
  rw [he, groupedResidual, show 2*2 = 4 by decide]
  apply congrArg (_ + ·)
  refine sum_congr rfl fun P _ => sum_congr rfl fun t _ => sum_congr rfl fun d hd' => ?_
  obtain ⟨ht, hu, _⟩ := hd.indices P t ⟨d, hd'⟩
  rw [le_antisymm hu ht]
  norm_num [removed, paired, Nat.doubleFactorial]

def zeroOffset (A : Coordinate ι κ) : Coordinate ι κ :=
  { A with ν := 0, strength := le_rfl }

omit [DecidableEq κ] [Nonempty ι] [Nonempty κ] in
theorem zeroOffset_centered (A : Coordinate ι κ) (M : ℕ) (z : ι × κ → ℝ) :
    (zeroOffset A).centered M z = weightedScore M A.c A.H (noiseMatrix z) := by
  have hz : weightedMean M A.c 0 = 0 := by
    refine sum_eq_zero fun k hk => ?_
    have h₁ := (mem_Icc.mp hk).1
    rw [zero_pow (by omega : k ≠ 0), mul_zero]
  simp only [Coordinate.centered, Coordinate.value, Coordinate.offset,
    Coordinate.level, zeroOffset, shift, mul_zero, Real.sqrt_zero, zero_smul, add_zero,
    signal, zero_mul, hz, sub_zero]

def doubleData (A : I → Coordinate ι κ) (u : I × Bool) :=
  if u.2 then A u.1 else zeroOffset (A u.1)

def doubleCoef (b : I → ℝ) (u : I × Bool) := if u.2 then b u.1 else -b u.1

omit [DecidableEq ι] [DecidableEq κ] [Nonempty ι] [Nonempty κ] [Fintype κ] [Fintype R] in
theorem double_zero (M : ℕ) (A : I → Coordinate ι κ) (s : I → R) (b : I → ℝ) :
    comparisonVar M (doubleData A) (fun u => s u.1) (doubleCoef b) = 0 := by
  unfold comparisonVar replicateForm
  refine sum_eq_zero fun i _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_eq_zero fun j _ => ?_
  rw [Fintype.sum_bool]
  by_cases h : s i.1 = s j
  · simp [h, doubleData, doubleCoef, Coordinate.comparison, zeroOffset]
  · simp [h]

/-- A difference is also a signed combination over twice the coordinates,
with the same replicates. Thus its quadratic sum has no comparison term. -/
theorem wickSum_two_mixed (M : ℕ) (A : I → Coordinate ι κ) (s : I → R) (b : I → ℝ) :
    wickSum 2 M A s b true =
      replicateForm (fun u : I × Bool => s u.1) (doubleCoef b)
        (fun i j => Coordinate.remainder M (doubleData A i) (doubleData A j)) := by
  have he (z : R → ι × κ → ℝ) :
      jointScore M A s b true z = jointScore M (doubleData A) (fun u => s u.1)
        (doubleCoef b) false z := by
    rw [jointScore, jointScore, Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_bool]
    simp [centeredScore, doubleData, doubleCoef, zeroOffset_centered]
    ring
  have hw := wickSum_two M (doubleData A) (fun u => s u.1) (doubleCoef b)
  rw [double_zero, zero_add] at hw
  rw [← hw, show 2 = 2*1 from rfl, ← even_power, ← even_power]
  simp only [he]

theorem regroupMixed_two (hsum :
    replicateForm (fun u : I × Bool => s u.1) (doubleCoef b)
      (fun i j => Coordinate.remainder M (doubleData A i) (doubleData A j)) =
      signedResidualSum D M) : RegroupMixed 1 M A s b D := by
  rw [RegroupMixed, Nat.mul_one, wickSum_two_mixed, hsum, groupedResidual, signedResidualSum]
  simp only [show 2*2 = 4 by decide, one_mul]

end
end GraphClustering.Cycle.Multi
