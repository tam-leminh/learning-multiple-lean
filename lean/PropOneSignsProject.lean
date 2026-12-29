module

public import PropOneSignsNormal
public import LikelihoodSignal
public import ReplicateSpike

/-! Prediction by the signs of projected rows. Ties are assigned the positive sign. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory
open scoped Classical Topology ENNReal NNReal RealInnerProductSpace ProbabilityTheory
namespace GraphClustering.Recovery

open GraphClustering.Probe PairCount Likelihood

variable {n p ℓ : ℕ} {c t δ : ℝ}

def positive (v : ℝ) : Bool := if 0 ≤ v then true else false

theorem measurable_positive : Measurable positive :=
  Measurable.ite measurableSet_Ici measurable_const measurable_const

theorem bit_mul_value (v : ℝ) : PairCount.bit (positive v) * v = |v| := by
  by_cases hv : 0 ≤ v
  · simp [positive,hv,PairCount.bit,abs_of_nonneg hv]
  simp [positive,hv,PairCount.bit,abs_of_neg (not_le.mp hv)]

theorem aligned_vote {r d G f : ℝ} (hr : |r| = 1) (hf : d ≤ r*f) :
    vote d (r*G) ≤ r * PairCount.bit (positive (f + G)) := by
  have hu := abs_eq (by norm_num : (0:ℝ) ≤ 1) |>.mp hr
  rw [vote]
  split
  next h =>
    have hpos : 0 < r*(f+G) := by linarith
    rcases hu with rfl | rfl
    · have hh : 0 ≤ f+G := by linarith
      simp [positive,hh,PairCount.bit]
    · have hh : ¬ 0 ≤ f+G := by linarith
      simp [positive,hh,PairCount.bit]
  exact (abs_le.mp (show |r*PairCount.bit (positive (f+G))| ≤ 1 by
    rw [abs_mul,hr,PairCount.abs_bit,one_mul])).1

def orientation (x : Likelihood.Draw n ℓ) (t : ℝ) (i : Fin n) :=
  PairCount.bit (positive t) * PairCount.bit (x i).2

theorem orientation_abs (x : Likelihood.Draw n ℓ) (t : ℝ) (i : Fin n) :
    |orientation x t i| = 1 := by
  rw [orientation,abs_mul,PairCount.abs_bit,PairCount.abs_bit,one_mul]

def predict (Y : Angular.Data n p) (u : E p) (i : Fin n) : Bool :=
  positive (Probe.matrix Y u i)

theorem measurable_predict :
    Measurable (fun v : Angular.Data n p × E p => predict v.1 v.2) := by
  apply Measurable.of_eval
  intro i
  have hm : Continuous (fun v : Angular.Data n p × E p => Probe.matrix v.1 v.2) :=
    (Probe.matrix_continuous.comp continuous_fst).clm_apply continuous_snd
  exact measurable_positive.comp ((PiLp.continuous_apply _ _ i).comp hm).measurable

theorem projected_feature (ν : ℝ) (x : Likelihood.Draw n ℓ) (z : Likelihood.Loads n)
    (w u : E p) (hν : 0 < ν) (hn : 0 < n) (hp : 0 < p) (i : Fin n) :
    Probe.matrix (Angular.feature ν (Likelihood.signed x z) w) u i =
      √(ν/√((n:ℝ)*p)) * ⟪w,u⟫ * PairCount.bit (x i).2 * √(z i) := by
  have h : √(√((n:ℝ)*p)*ν) / (√n * √p) = √(ν/√((n:ℝ)*p)) := by
    rw [← Real.sqrt_mul (by positivity),← Real.sqrt_div (by positivity)]
    congr 1
    rw [← Real.sq_sqrt (by positivity : 0 ≤ (n:ℝ)*p)]
    rw [Real.sqrt_sq (sqrt_nonneg _)]
    field_simp
  rw [Angular.feature, Replicate.matrix_smul,Probe.matrix_outer]
  change (√(√((n:ℝ)*p)*ν) • (InnerProductSpace.rankOne ℝ ((√n)⁻¹ • Likelihood.signed x z)
    ((√p)⁻¹ • w)) u) i = _
  rw [InnerProductSpace.rankOne_apply,real_inner_smul_left]
  simp only [Likelihood.signed, PiLp.smul_apply, smul_eq_mul]
  rw [← h]
  ring

theorem projected_bias {w u : E p} {ν : ℝ} (_hc : 0 < c)
    (h : c ≤ √(ν/√((n:ℝ)*p)) * |⟪w,u⟫|) (x : Likelihood.Draw n ℓ)
    (z : Likelihood.Loads n) (hν : 0 < ν) (hn : 0 < n) (hp : 0 < p) (i : Fin n) :
    bias z (c/2) i ≤ orientation x ⟪w,u⟫ i *
      Probe.matrix (Angular.feature ν (Likelihood.signed x z) w) u i := by
  rw [projected_feature ν x z w u hν hn hp,orientation]
  have hsq := PairCount.bit_sq (x i).2
  calc
    _ ≤ √(ν/√((n:ℝ)*p)) * |⟪w,u⟫| * √(z i) := by
      rw [bias]
      split
      next hi =>
        have hs : 1/2 ≤ √(z i) := Real.le_sqrt_of_sq_le (by linarith)
        exact (show c/2 = c*(1/2) by ring).le.trans (mul_le_mul h hs (by norm_num) (by positivity))
      positivity
    _ = _ := by
      rw [← bit_mul_value]
      linear_combination (-PairCount.bit (positive ⟪w,u⟫) *
        √(ν/√((n:ℝ)*p)) * ⟪w,u⟫ * √(z i)) * hsq

end GraphClustering.Recovery
end
