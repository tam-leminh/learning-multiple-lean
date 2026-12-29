module

public import RowStatsGaussian

/-! Conditional moments for arbitrary graph-dependent row weights. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.Inference GraphClustering.PairTest GraphClustering.Replicate GraphClustering.Cycle GraphClustering.LoadingPath
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.RowStats

variable {ℓ n p m : ℕ} {P : Population ℓ} {F : Classes ℓ}
variable {δ R b l u v a c M K t : ℝ} {η : Param ℓ} {g : Cube.Given}
variable {x : Fin n → Label ℓ} {z d : Fin n → ℝ} {w : Probe.E p}


def coeff (P : Population ℓ) (n p : ℕ) := P.ν / √((n:ℝ)*p)
def gain (P : Population ℓ) (n p : ℕ) := p * coeff P n p

def weighted (d : Fin n → ℝ) (Y : Angular.Data n p) :=
  excess (fun e => d e.1) Y

def normSum (d : Fin n → ℝ) := ∑ i, (d i)^2
def mix (d z : Fin n → ℝ) := ∑ i, d i * z i

theorem sig_sq (P : Population ℓ) (hs : Probe.Side n p b) (w : Probe.E p) (x : Fin n → Label ℓ)
    (hz : ∀ i, z i ∈ Set.Icc (0:ℝ) 2) (i : Fin n) (j : Fin p) :
    (Likelihood.signal P w x z (i,j))^2 = coeff P n p * z i * (w j)^2 := by
  have hn := hs.hn
  have hp := hs.hp
  have hν := P.strength
  change (√(√((n:ℝ)*p) * P.ν) * ((√n)⁻¹ * (PairCount.bit (x i).2 * √(z i)) *
    ((√p)⁻¹ * w j)))^2 = _
  simp only [mul_pow,inv_pow,Real.sq_sqrt (by positivity : 0 ≤ √((n:ℝ)*p) * P.ν),
    Real.sq_sqrt (Nat.cast_nonneg n), Real.sq_sqrt (Nat.cast_nonneg p),
    Real.sq_sqrt (hz i).1,PairCount.bit_sq,coeff]
  have hr := Real.sq_sqrt (by positivity : 0 ≤ (n:ℝ)*p)
  field_simp
  ring_nf
  rw [hr]

theorem energy (P : Population ℓ) (hs : Probe.Side n p b) (w : Probe.E p)
    (x : Fin n → Label ℓ) (hz : ∀ i, z i ∈ Set.Icc (0:ℝ) 2) (d : Fin n → ℝ) :
    (∑ e : Fin n × Fin p, d e.1 * (Likelihood.signal P w x z e)^2) =
      coeff P n p * mix d z * lengthSq w := by
  rw [Fintype.sum_prod_type,mix,mul_sum,sum_mul,lengthSq]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [sig_sq P hs w x hz]
  ring

theorem fixed_mean (P : Population ℓ) (hs : Probe.Side n p b) (w : Probe.E p)
    (x : Fin n → Label ℓ) (hz : ∀ i, z i ∈ Set.Icc (0:ℝ) 2) (d : Fin n → ℝ) :
    Bound (stdGaussian (Angular.Data n p)) (fun Z => weighted d (Z + Likelihood.signal P w x z))
      (coeff P n p * mix d z * lengthSq w)
      (2*p*normSum d + 4*coeff P n p*mix (fun i => d i^2) z*lengthSq w +
        (coeff P n p*mix d z)^2 * (lengthSq w)^2) := by
  have h := excess_bound (fun e : Fin n × Fin p => d e.1) (Likelihood.signal P w x z)
  rw [energy P hs w x hz d] at h
  refine h.weaken ?_
  have hv : ∑ e : Fin n × Fin p, (d e.1)^2 * 2 = 2 * p * normSum d := by
    rw [Fintype.sum_prod_type,normSum,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  have he := energy P hs w x hz fun i => d i ^ 2
  simp only [mul_add,sum_add_distrib,hv]
  simp_rw [show ∀ e : Fin n × Fin p, (d e.1)^2 * (4 * (Likelihood.signal P w x z e)^2) =
    4 * (d e.1^2 * (Likelihood.signal P w x z e)^2) from fun _ => by ring]
  rw [← mul_sum,he]
  exact le_of_eq (by ring)

theorem mix_sq (d : Fin n → ℝ) (hz : ∀ i, z i ∈ Set.Icc (0:ℝ) 2) :
    mix d z ^ 2 ≤ normSum d * (n * 4) := by
  refine (sum_mul_sq_le_sq_mul_sq univ d z).trans (mul_le_mul_of_nonneg_left ?_
    (sum_nonneg fun _ _ => sq_nonneg _))
  have h : ∀ i, (z i)^2 ≤ 4 := fun i => by nlinarith [(hz i).1,(hz i).2]
  simpa using sum_le_sum (s := univ) fun i _ => h i

theorem mix_weight (d : Fin n → ℝ) (hz : ∀ i, z i ∈ Set.Icc (0:ℝ) 2) :
    mix (fun i => (d i)^2) z ≤ normSum d * 2 := by
  rw [normSum,sum_mul]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hz i).2 (sq_nonneg _)

end GraphClustering.RowStats
end
