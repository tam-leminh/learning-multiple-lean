module

public import PairSigns

/-! An inflated three-point loading distribution, the graph tilt and the resulting average over signs. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory
open scoped Classical Topology ENNReal NNReal RealInnerProductSpace ProbabilityTheory
namespace GraphClustering.LoadingPath

open PairCount

variable {n p : ℕ} {u r A ν β x y : ℝ}

def inflated (u : ℝ) : Fin 3 → ℝ := ![1-2*u,u,u]

def tilt (R : Fin n → ℝ) (t : ℝ) (z : Fin n → Bool) :=
  exp (t * (∑ i, R i * bit (z i))^2 / (2*n))

def signKernel (a : Fin n → ℝ) (r u β : ℝ) :=
  ∑ z : Fin n → Bool, ((1/2 : ℝ)^n) * tilt a r z *
    ∏ i, (∑ j : Fin 3, ∑ k : Fin 3, inflated u j * inflated u k *
      exp (β * bit (z i) * √(j.val:ℝ) * √(k.val:ℝ)))

theorem inflated_nonneg (hu : 1/3 ≤ u) (hu' : u ≤ 1/2) (j : Fin 3) :
    0 ≤ inflated u j := by
  fin_cases j <;> simp [inflated] <;> linarith

theorem inflated_sum (u : ℝ) : ∑ j, inflated u j = 1 := by
  simp [Fin.sum_univ_three,inflated]
  ring

theorem tilt_pos (a : Fin n → ℝ) (t : ℝ) (z : Fin n → Bool) :
    0 < tilt a t z := exp_pos _

theorem signKernel_nonneg (a : Fin n → ℝ) (r : ℝ) (hu : 1/3 ≤ u) (hu' : u ≤ 1/2)
    (β : ℝ) : 0 ≤ signKernel a r u β := by
  refine sum_nonneg fun z _ => mul_nonneg (mul_nonneg (by positivity) (tilt_pos _ _ _).le)
    (prod_nonneg fun i _ => sum_nonneg fun j _ => sum_nonneg fun k _ => ?_)
  exact mul_nonneg (mul_nonneg (inflated_nonneg hu hu' j) (inflated_nonneg hu hu' k))
    (exp_pos _).le

end GraphClustering.LoadingPath
end
