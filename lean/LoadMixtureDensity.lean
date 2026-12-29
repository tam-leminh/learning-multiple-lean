module

public import LoadMixtureLaw

/-! The density of the actual one-network experiment under a common reference. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory GraphClustering.Degree GraphClustering.LocalLaw
open scoped Topology ENNReal RealInnerProductSpace Classical
namespace GraphClustering.LoadingPath

open ProbabilityTheory Probe Angular PairTest

variable {ℓ n p : ℕ} {P Q : Population ℓ} {K : ℝ} {a : Cell ℓ}

def localDensity (P : Population ℓ) (a : Cell ℓ) (x : Types ℓ n) (ρ : Measure (E p)) :=
  densityMix (block P x ρ) (weights (array a x))

def obsDensity (P : Population ℓ) (a : Cell ℓ) (o : Obs n p) :=
  ∑ x : Types ℓ n, prior P x * (mass P x o.1 * localDensity P a x (stdGaussian (E p)) o)

theorem localDensity_nonneg (h : Sparse P n K) (ha : ∀ i j, 0 ≤ a i j)
    (x : Types ℓ n) (ρ : Measure (E p)) (o : Obs n p) :
    0 ≤ localDensity P a x ρ o :=
  densityMix_nonneg (block_nonneg h _ _) (weights_nonneg fun i => ha (x i)) _

theorem obsDensity_nonneg (h : Sparse P n K) (ha : ∀ i j, 0 ≤ a i j) (o : Obs n p) :
    0 ≤ obsDensity P a o :=
  sum_nonneg fun _ _ => mul_nonneg (prior_pos _ _) (mul_nonneg (h.mass_nonneg _ _)
    (localDensity_nonneg h ha _ _ _))

theorem localDensity_meas (P : Population ℓ) (a : Cell ℓ) (x : Types ℓ n)
    (ρ : Measure (E p)) [IsFiniteMeasure ρ] :
    Measurable (localDensity P a x ρ) :=
  mix_measurable (block_meas P x ρ) _

theorem obsDensity_meas (P : Population ℓ) (a : Cell ℓ) :
    Measurable (obsDensity (n := n) (p := p) P a) := by
  refine Finset.measurable_fun_sum _ fun x _ => measurable_const.mul ?_
  exact ((measurable_of_countable (mass P x)).comp measurable_fst).mul (localDensity_meas _ _ _ _)

private theorem local_expand (P : Population ℓ) (a : Cell ℓ) (x : Types ℓ n)
    (g : Graph n) (y : Data n p) :
    prior P x * (mass P x g * localDensity P a x (stdGaussian (E p)) (g,y)) =
      ∑ z, ∑ b, atomMass P a x z g b * gaussianMix (stdGaussian (E p)) (drift P.ν z b) y := by
  unfold localDensity densityMix block
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by unfold atomMass; ring

private def atomTest (ν : ℝ) (z : Spins n) (b : Atoms n) (g : Graph n)
    (F : Obs n p → ℝ≥0∞) :=
  ∫⁻ w, ∫⁻ y, F (g,y + drift ν z b w) ∂stdGaussian (Data n p) ∂stdGaussian (E p)

private theorem oneLaw_test [NeZero ℓ] [IsProbabilityMeasure (Empirical.law Q n)]
    (h : Sparse P n K) (hr : Realizes P Q a) (ha : ∀ i j, 0 ≤ a i j)
    {F : Obs n p → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ o, F o ∂oneLaw Q n p) =
      ∑ x, ∑ z, ∑ g, ∑ b, ENNReal.ofReal (atomMass P a x z g b) * atomTest P.ν z b g F := by
  let f (r : E p × Vertex n ℓ) := ∫⁻ y, F (oneRead Q (r,y)) ∂stdGaussian (Data n p)
  have hf : Measurable f := (hF.comp (measurable_oneRead Q)).lintegral_prod_right'
  rw [oneLaw,lintegral_map hF (measurable_oneRead Q),
    lintegral_prod (fun r => F (oneRead Q r)) (hF.comp (measurable_oneRead Q)).aemeasurable]
  change (∫⁻ r, f r ∂(stdGaussian (E p)).prod (Empirical.law Q n)) = _
  rw [lintegral_prod_symm _ hf.aemeasurable]
  apply Eq.trans (vertex_lint h hr ha (hf.lintegral_prod_left') (fun _ _ _ _ => rfl))
  refine sum_congr rfl fun x _ => sum_congr rfl fun z _ =>
    sum_congr rfl fun g _ => sum_congr rfl fun b _ => ?_
  unfold f oneRead Likelihood.signal atomTest
  rw [hr.nu]
  rfl

private theorem obsDensity_expand (h : Sparse P n K) (ha : ∀ i j, 0 ≤ a i j)
    (g : Graph n) (y : Data n p) :
    ENNReal.ofReal (obsDensity P a (g,y)) =
      ∑ x, ∑ z, ∑ b, ENNReal.ofReal (atomMass P a x z g b) *
        ENNReal.ofReal (gaussianMix (stdGaussian (E p)) (drift P.ν z b) y) := by
  have hn (x : Types ℓ n) (z : Spins n) (b : Atoms n) :=
    mul_nonneg (atomMass_nonneg h ha x z g b)
      (gaussianMix_pos (stdGaussian (E p)) (drift P.ν z b) y)
  unfold obsDensity
  simp_rw [local_expand]
  rw [ENNReal.ofReal_sum_of_nonneg (fun x _ => sum_nonneg fun z _ =>
    sum_nonneg fun b _ => hn x z b)]
  refine sum_congr rfl fun x _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun z _ => sum_nonneg fun b _ => hn x z b)]
  refine sum_congr rfl fun z _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun b _ => hn x z b)]
  exact sum_congr rfl fun b _ => ENNReal.ofReal_mul (atomMass_nonneg h ha x z g b)

private theorem obsDensity_test (h : Sparse P n K) (ha : ∀ i j, 0 ≤ a i j)
    {F : Obs n p → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ o, ENNReal.ofReal (obsDensity P a o) * F o ∂reference 1 p) =
      ∑ x, ∑ z, ∑ g, ∑ b, ENNReal.ofReal (atomMass P a x z g b) * atomTest P.ν z b g F := by
  rw [reference_lintegral 1 (F := fun o => ENNReal.ofReal (obsDensity P a o) * F o)
    ((obsDensity_meas P a).ennreal_ofReal.mul hF)]
  simp only [Pi.one_apply,ENNReal.ofReal_one,one_mul]
  conv_rhs =>
    arg 2
    ext
    rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun g _ => ?_
  have hm : Measurable (fun y => F (g,y)) := hF.comp (measurable_const.prodMk measurable_id)
  have hm' (x : Types ℓ n) (z : Spins n) (b : Atoms n) : Measurable (fun y =>
      ENNReal.ofReal (atomMass P a x z g b) *
        (ENNReal.ofReal (gaussianMix (stdGaussian (E p)) (drift P.ν z b) y) * F (g,y))) :=
    measurable_const.mul (((gaussianMix_meas _ (drift_cont _ _ _).measurable).ennreal_ofReal).mul hm)
  simp_rw [obsDensity_expand h ha,sum_mul,mul_assoc]
  rw [lintegral_finsetSum _ (fun x _ => Finset.measurable_fun_sum _ fun z _ =>
    Finset.measurable_fun_sum _ fun b _ => hm' x z b)]
  refine sum_congr rfl fun x _ => ?_
  rw [lintegral_finsetSum _ (fun z _ => Finset.measurable_fun_sum _ fun b _ => hm' x z b)]
  refine sum_congr rfl fun z _ => ?_
  rw [lintegral_finsetSum _ (fun b _ => hm' x z b)]
  refine sum_congr rfl fun b _ => ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    gaussianMix_test (stdGaussian (E p)) (drift_cont P.ν z b).measurable hm]
  rfl


theorem oneLaw_density [NeZero ℓ] [IsProbabilityMeasure (Empirical.law Q n)]
    (h : Sparse P n K) (hr : Realizes P Q a) (ha : ∀ i j, 0 ≤ a i j) (p : ℕ) :
    oneLaw Q n p = (reference (n := n) 1 p).withDensity
      (fun o => ENNReal.ofReal (obsDensity P a o)) := by
  ext S hS
  have ht : Measurable (S.indicator (fun _ => (1:ℝ≥0∞))) :=
    measurable_const.indicator hS
  have he := (oneLaw_test h hr ha ht).trans (obsDensity_test h ha ht).symm
  rw [withDensity_apply _ hS]
  have he' (o : Obs n p) : ENNReal.ofReal (obsDensity P a o) *
      S.indicator (fun _ => (1:ℝ≥0∞)) o =
      S.indicator (fun z => ENNReal.ofReal (obsDensity P a z)) o := by
    by_cases ho : o ∈ S <;> simp [ho]
  simpa only [he',lintegral_indicator hS,setLIntegral_one] using he

end GraphClustering.LoadingPath
end

