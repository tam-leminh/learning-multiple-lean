module

public import LoadMixtureReference

/-! Conditional observation density for fixed propensities and loading atoms. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory GraphClustering.Degree GraphClustering.LocalLaw
open scoped Topology ENNReal RealInnerProductSpace Classical
namespace GraphClustering.LoadingPath

open ProbabilityTheory Probe Angular PairCount

variable {ℓ n p : ℕ} {P Q : Population ℓ} {K ν : ℝ} {ρ : Measure (E p)} [IsFiniteMeasure ρ]

def atomValues (b : Atoms n) : Fin n → ℝ := fun i => (b i).val

def signalVec (z : Spins n) (b : Atoms n) : E n :=
  WithLp.toLp 2 fun i => bit (z i) * √((b i).val:ℝ)

def drift (ν : ℝ) (z : Spins n) (b : Atoms n) (w : E p) : Data n p :=
  feature ν (signalVec z b) w

theorem drift_cont (ν : ℝ) (z : Spins n) (b : Atoms n) :
    Continuous (drift (p := p) ν z b) := by
  unfold drift feature
  have hc : Continuous (fun w : E p => ((√n)⁻¹ • signalVec z b,(√p)⁻¹ • w)) := by fun_prop
  exact (outer_continuous.comp hc).const_smul (√(√((n:ℝ)*p)*ν))

theorem drift_dot (ν : ℝ) (z v : Spins n) (b c : Atoms n) (w d : E p) :
    exp ⟪drift ν z b w,drift ν v c d⟫ =
      ∏ i, interaction (coeff n ν ν w d) (overlap z v i) (b i) (c i) := by
  rw [drift,drift,pair_feature,PiLp.inner_apply,mul_sum,Real.exp_sum]
  refine prod_congr rfl fun i _ => ?_
  simp only [interaction,overlap_bit,signalVec,WithLp.ofLp_toLp,Real.inner_apply]
  congr 1
  ring

def block (P : Population ℓ) (x : Types ℓ n) (ρ : Measure (E p)) (b : Atoms n)
    (o : Obs n p) :=
  ∑ z : Spins n, (fair n * ratio P x z o.1) * gaussianMix ρ (drift P.ν z b) o.2

theorem block_nonneg (h : Sparse P n K) (x : Types ℓ n) (ρ : Measure (E p))
    (b : Atoms n) (o : Obs n p) : 0 ≤ block P x ρ b o :=
  sum_nonneg fun z _ => mul_nonneg (mul_nonneg (fair_pos _).le (h.ratio_nonneg x z o.1))
    (gaussianMix_pos _ _ _)

theorem block_meas (P : Population ℓ) (x : Types ℓ n) (ρ : Measure (E p))
    [IsFiniteMeasure ρ] (b : Atoms n) : Measurable (block P x ρ b) := by
  apply Finset.measurable_fun_sum
  intro z _
  exact (measurable_const.mul ((measurable_of_countable (ratio P x z)).comp measurable_fst)).mul
    ((gaussianMix_meas ρ (drift_cont _ _ _).measurable).comp measurable_snd)

theorem block_slice (P : Population ℓ) (x : Types ℓ n) (ρ : Measure (E p))
    [IsFiniteMeasure ρ] (b : Atoms n) (g : Graph n) :
    Integrable (fun y => block P x ρ b (g,y)) (stdGaussian (Data n p)) := by
  refine integrable_finsetSum univ fun z _ => ?_
  exact (gaussianMix_integral ρ (drift_cont P.ν z b).measurable).1.const_mul
    (fair n * ratio P x z g)

theorem block_integral (h : Sparse P n K) (x : Types ℓ n) (ρ : Measure (E p))
    [IsFiniteMeasure ρ] (b : Atoms n) :
    (∫ o, block P x ρ b o ∂reference (mass P x) p) = ρ.real Set.univ := by
  rw [(reference_integral (h.mass_nonneg x) (block_meas P x ρ b) (block_slice P x ρ b)).2]
  have he (g : Graph n) : (∫ y, block P x ρ b (g,y) ∂stdGaussian (Data n p)) =
      ∑ z : Spins n, (fair n * ratio P x z g) * ρ.real Set.univ := by
    unfold block
    rw [integral_finsetSum _ (fun z _ =>
      (gaussianMix_integral ρ (drift_cont P.ν z b).measurable).1.const_mul
        (fair n * ratio P x z g))]
    exact sum_congr rfl fun z _ => by
      rw [integral_const_mul,(gaussianMix_integral ρ (drift_cont P.ν z b).measurable).2]
  simp_rw [he,mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ _z : Spins n, fair n * ρ.real Set.univ := by
      refine sum_congr rfl fun z _ => ?_
      calc
        _ = ∑ g, (mass P x g * ratio P x z g) * (fair n * ρ.real Set.univ) :=
          sum_congr rfl fun _ _ => by ring
        _ = _ := by rw [← sum_mul,h.ratio_sum,one_mul]
    _ = _ := by rw [← sum_mul,fair_sum,one_mul]

theorem block_add (P : Population ℓ) (x : Types ℓ n) (ρ σ : Measure (E p))
    [IsFiniteMeasure ρ] [IsFiniteMeasure σ] (b : Atoms n) (o : Obs n p) :
    block P x (ρ+σ) b o = block P x ρ b o + block P x σ b o := by
  unfold block
  rw [← sum_add_distrib]
  exact sum_congr rfl fun z _ => by
    rw [gaussianMix_add ρ σ (drift_cont P.ν z b).measurable,mul_add]

end GraphClustering.LoadingPath
end
