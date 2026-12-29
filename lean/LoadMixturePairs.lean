module

public import LoadMixtureModel

/-! Evaluate the Gram matrix by integrating two independent truncated directions. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory GraphClustering.Degree GraphClustering.LocalLaw
open scoped Topology ENNReal RealInnerProductSpace Classical
namespace GraphClustering.LoadingPath

open ProbabilityTheory Probe Angular PairCount

variable {ℓ n p : ℕ} {P Q : Population ℓ} {K ν : ℝ} {ρ : Measure (E p)} [IsFiniteMeasure ρ]

variable {S : Set (E p)}

def trim (S : Set (E p)) := (stdGaussian (E p)).restrict S

instance (S : Set (E p)) : IsFiniteMeasure (trim S) := by unfold trim; infer_instance

theorem trim_integrable {f : E p × E p → ℝ} (hS : IsCompact S) (hf : Continuous f) :
    Integrable f ((trim S).prod (trim S)) := by
  rw [trim,Measure.prod_restrict]
  exact hf.continuousOn.integrableOn_compact (hS.prod hS)

private def productMean (ν : ℝ) (b c : Atoms n) (z : Spins n) (w : E p × E p) :=
  ∏ i, interaction (coeff n ν ν w.1 w.2) (z i) (b i) (c i)

private theorem productMean_cont (ν : ℝ) (b c : Atoms n) (z : Spins n) :
    Continuous (productMean (p := p) ν b c z) := by
  unfold productMean interaction coeff
  fun_prop

private theorem block_slice_pair (hS : IsCompact S) (P : Population ℓ) (x : Types ℓ n)
    (b c : Atoms n) (g : Graph n) :
    Integrable (fun y => block P x (trim S) b (g,y) * block P x (trim S) c (g,y))
      (stdGaussian (Data n p)) ∧
    (∫ y, block P x (trim S) b (g,y) * block P x (trim S) c (g,y)
      ∂stdGaussian (Data n p)) =
    ∑ z : Spins n, ∑ v : Spins n, (fair n * ratio P x z g) * (fair n * ratio P x v g) *
      ∫ w, productMean P.ν b c (overlap z v) w ∂(trim S).prod (trim S) := by
  let A := fun r : Atoms n => fun z : Spins n =>
    gaussianMix (trim S) (drift P.ν z r)
  have hp (z v : Spins n) :
      Integrable (fun y => A b z y * A c v y) (stdGaussian (Data n p)) ∧
      (∫ y, A b z y * A c v y ∂stdGaussian (Data n p)) =
        ∫ w, productMean P.ν b c (overlap z v) w ∂(trim S).prod (trim S) := by
    have he : (fun w : E p × E p => exp ⟪drift P.ν z b w.1,drift P.ν v c w.2⟫) =
        productMean P.ν b c (overlap z v) := funext fun w => drift_dot _ _ _ _ _ _ _
    rw [← he]
    refine gaussianMix_pair (drift_cont _ _ _).measurable (drift_cont _ _ _).measurable ?_
    rw [he]
    exact trim_integrable hS (productMean_cont _ _ _ _)
  let f := fun z v => (fair n * ratio P x z g) * (fair n * ratio P x v g)
  have he (y : Data n p) :
      block P x (trim S) b (g,y) * block P x (trim S) c (g,y) =
        ∑ z, ∑ v, f z v * (A b z y * A c v y) := by
    rw [block,block,sum_mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _
  have hi (z v : Spins n) := (hp z v).1.const_mul (f z v)
  simp_rw [he]
  refine ⟨integrable_finsetSum univ fun z _ => integrable_finsetSum univ fun v _ => hi z v,?_⟩
  rw [integral_finsetSum _ (fun z _ => integrable_finsetSum univ fun v _ => hi z v)]
  refine sum_congr rfl fun z _ => ?_
  rw [integral_finsetSum _ (fun v _ => hi z v)]
  exact sum_congr rfl fun v _ => by rw [integral_const_mul,(hp z v).2]

theorem block_pair (h : Sparse P n K) (hS : IsCompact S) (x : Types ℓ n) (b c : Atoms n) :
    Integrable (fun o => block P x (trim S) b o * block P x (trim S) c o)
      (reference (mass P x) p) ∧
    pairing (reference (mass P x) p) (block P x (trim S)) b c =
      ∫ w, signsGram (boost P x) (coeff n P.ν P.ν w.1 w.2) b c ∂(trim S).prod (trim S) := by
  have hr := reference_integral (h.mass_nonneg x)
    (F := fun o => block P x (trim S) b o * block P x (trim S) c o)
    ((block_meas _ _ _ _).mul (block_meas _ _ _ _))
    (fun g => (block_slice_pair hS P x b c g).1)
  refine ⟨hr.1,hr.2.trans ?_⟩
  simp_rw [(block_slice_pair hS P x b c _).2,mul_sum]
  rw [sum_comm]
  conv_lhs =>
    arg 2
    ext
    rw [sum_comm]
  let v (z : Spins n) := spinProd (boost P x) z *
    ∫ w, productMean P.ν b c z w ∂(trim S).prod (trim S)
  apply Eq.trans _ (Eq.trans (overlap_avg v) ?_)
  · refine sum_congr rfl fun z _ => sum_congr rfl fun y _ => ?_
    unfold v
    rw [← h.ratio_pair, sum_mul, mul_sum]
    exact sum_congr rfl fun g _ => by ring
  change _ = ∫ w, ∑ z : Spins n, fair n * spinProd (boost P x) z * productMean P.ν b c z w
    ∂(trim S).prod (trim S)
  rw [integral_finsetSum _ (fun z _ => (trim_integrable hS
    (productMean_cont P.ν b c z)).const_mul (fair n * spinProd (boost P x) z))]
  exact sum_congr rfl fun z _ => by rw [integral_const_mul,mul_assoc]

end GraphClustering.LoadingPath
end
