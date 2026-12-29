module

public import CycleMeanMatching
public import CycleMeanOrthogonal
public import Mathlib.Probability.Moments.Variance

/-! Weighted scores. The moment calculation includes different weights and
different deterministic shifts of a common noise replicate. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Matrix Finset
namespace GraphClustering.Cycle
noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]

/-- The observable, before subtracting its mean as in (55). -/
def weightedScore (M : ℕ) (a : ℕ → ℝ) (H : Matrix ι ι ℝ) (Y : Matrix ι κ ℝ) : ℝ :=
  ∑ k ∈ Icc 3 M, a k / (2*k) * cycle k H Y

def weightedMean (M : ℕ) (a : ℕ → ℝ) (s : ℝ) : ℝ :=
  ∑ k ∈ Icc 3 M, a k / (2*k) * s^k

theorem memLp_weightedScore (M : ℕ) (a : ℕ → ℝ) (H : Matrix ι ι ℝ) (Y : Matrix ι κ ℝ) :
    MemLp (fun z => weightedScore M a H (noiseMatrix z + Y)) 2 (noise (ι × κ)) := by
  unfold weightedScore
  apply memLp_finsetSum
  intro k _
  apply MemLp.const_mul
  apply (memLp_two_iff_integrable_sq (integrable_cycle k H Y).1).mpr
  simpa only [sq] using integrable_cycle_mul k k H H Y Y

theorem integral_weightedScore [Nonempty ι] [Nonempty κ] (M : ℕ) (a : ℕ → ℝ)
    (H : Matrix ι ι ℝ) {ν : ℝ} (hν : 0 ≤ ν) (X : ι → ℝ) (U : κ → ℝ) :
    (∫ z, weightedScore M a H (noiseMatrix z + shift (cycleScale ι κ) ν X U)
      ∂noise (ι × κ)) = weightedMean M a (signal H ν X U) := by
  unfold weightedScore weightedMean
  rw [integral_finsetSum _ (fun k _ => (integrable_cycle k H
    (shift (cycleScale ι κ) ν X U)).const_mul (a k / (2*k)))]
  refine sum_congr rfl fun k hk => ?_
  have hk' : 0 < k := lt_of_lt_of_le (by decide : 0 < 3) (mem_Icc.mp hk).1
  rw [integral_const_mul, cycle_mean H hν X U hk']

/-- The finite, uncentred second moment of two orders. -/
def rawPair (H G : Matrix ι ι ℝ) (Y T : Matrix ι κ ℝ) (k l : ℕ) : ℝ :=
  pairingSum (tracePolynomial κ H k) (tracePolynomial κ G l)
    (fun e => Y e.1 e.2) (fun e => T e.1 e.2) / cycleScale ι κ ^ (k + l)

theorem integral_weightedScore_mul (M : ℕ) (a b : ℕ → ℝ) (H G : Matrix ι ι ℝ)
    (Y T : Matrix ι κ ℝ) :
    (∫ z, weightedScore M a H (noiseMatrix z + Y) * weightedScore M b G (noiseMatrix z + T)
      ∂noise (ι × κ)) =
      ∑ k ∈ Icc 3 M, ∑ l ∈ Icc 3 M, (a k / (2*k)) * (b l / (2*l)) * rawPair H G Y T k l := by
  have h (k l : ℕ) := (integrable_cycle_mul k l H G Y T).const_mul
    ((a k / (2*k)) * (b l / (2*l)))
  unfold weightedScore
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  simp_rw [mul_mul_mul_comm (a _ / _) _ (b _ / _)]
  rw [integral_finsetSum _ (fun k _ => integrable_finsetSum _ (fun l _ => h k l))]
  refine sum_congr rfl fun k _ => ?_
  rw [integral_finsetSum _ (fun l _ => h k l)]
  refine sum_congr rfl fun l _ => ?_
  rw [integral_const_mul, integral_cycle_mul, rawPair]

end
end GraphClustering.Cycle
