module

public import PropOneNullGram
public import LoadTensorBase

/-! Randomized sign estimates and their expected absolute overlap. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory GraphClustering.Degree GraphClustering.LocalLaw
open scoped Topology ENNReal RealInnerProductSpace Classical
open ProbabilityTheory GraphClustering.PairTest GraphClustering.Reference GraphClustering.Probe
open GraphClustering.Angular GraphClustering.Likelihood GraphClustering.PairCount
namespace GraphClustering.Recovery

variable {n p ℓ : ℕ} {δ T K H b y ε : ℝ} {P : Population ℓ}
variable {w v : E p} {g : Graph n} {a : Aux n ℓ} {x j : Draw n ℓ} {z t : Loads n}
variable {U : Set (Vertex n ℓ)}


abbrev Estimator (n p : ℕ) := Kernel (LoadingPath.Obs n p) (Spins n)

def reward (A : Estimator n p) (s : Spins n) (r : LoadingPath.Obs n p) :=
  ∑ t, A r {t} * ENNReal.ofReal (overlap s t)

theorem reward_meas (A : Estimator n p) (s : Spins n) : Measurable (reward A s) :=
  Finset.measurable_fun_sum _ fun t _ =>
    (A.measurable_coe (measurableSet_singleton t)).mul_const _

theorem prob_sum (A : Estimator n p) [IsMarkovKernel A] (r : LoadingPath.Obs n p) :
    ∑ t, A r {t} = 1 := by
  simp

theorem reward_le (A : Estimator n p) [IsMarkovKernel A] (s : Spins n) (r : LoadingPath.Obs n p) :
    reward A s r ≤ 1 := by
  refine le_trans (sum_le_sum fun t _ => mul_le_of_le_one_right zero_le ?_) (prob_sum A r).le
  exact (ENNReal.ofReal_le_ofReal (overlap_le s t)).trans_eq ENNReal.ofReal_one

theorem gram_reward (hn : 0 < n) (he : 0 < ε)
    (l : Spins n → ℝ≥0∞) (A : Estimator n p) [IsMarkovKernel A] (r : LoadingPath.Obs n p) :
    ∑ s, l s * reward A s r ≤
      ENNReal.ofReal ε * ∑ s, l s + ENNReal.ofReal ε +
        ENNReal.ofReal ε⁻¹ * tailMass l (ε^2) := by
  unfold reward
  conv_lhs => simp only [mul_sum]
  rw [sum_comm]
  let c := ENNReal.ofReal ε * ∑ s, l s + ENNReal.ofReal ε +
    ENNReal.ofReal ε⁻¹ * tailMass l (ε^2)
  refine le_trans (b := ∑ t, A r {t} * c) ?_ (by rw [← sum_mul,prob_sum,one_mul])
  refine sum_le_sum fun t _ => le_trans ?_ (mul_le_mul_right (gram hn he l t) _)
  rw [mul_sum]
  exact (sum_congr rfl fun s _ => mul_left_comm _ _ _).le

def payoff (P : Population ℓ) (A : Estimator n p) (v : E p × Vertex n ℓ) :=
  ∫⁻ Y, reward A (marks v.2.1.1) (LoadingPath.oneRead P (v,Y)) ∂stdGaussian (Data n p)

theorem payoff_le (P : Population ℓ) (A : Estimator n p) [IsMarkovKernel A]
    (v : E p × Vertex n ℓ) : payoff P A v ≤ 1 :=
  (lintegral_mono (fun Y => reward_le A (marks v.2.1.1) (LoadingPath.oneRead P (v,Y)))).trans_eq
    (by simp)

def meanOverlap (P : Population ℓ) (A : Estimator n p) : ℝ :=
  (∫⁻ v, payoff P A v ∂drawLaw P n p).toReal

end GraphClustering.Recovery
end
