module

public import LoadMixtureGaussian

/-! Reference observation measures with a finite graph marginal. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory GraphClustering.Degree GraphClustering.LocalLaw
open scoped Topology ENNReal RealInnerProductSpace Classical
namespace GraphClustering.LoadingPath

open ProbabilityTheory Angular

variable {n p ℓ : ℕ} {P : Population ℓ} {K : ℝ}

def reference (q : Graph n → ℝ) (p : ℕ) : Measure (Obs n p) :=
  ∑ g, ENNReal.ofReal (q g) • (stdGaussian (Data n p)).map (Prod.mk g)

instance (q : Graph n → ℝ) (p : ℕ) : IsFiniteMeasure (reference q p) := by
  constructor
  simp only [reference,sum_apply,smul_apply,smul_eq_mul,measure_univ,mul_one]
  exact ENNReal.sum_lt_top.mpr (fun _ _ => ENNReal.ofReal_lt_top)

theorem Sparse.reference_prob (h : Sparse P n K) (x : Types ℓ n) (p : ℕ) :
    IsProbabilityMeasure (reference (mass P x) p) := by
  constructor
  simp only [reference,sum_apply,smul_apply,smul_eq_mul,measure_univ,mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun g _ => h.mass_nonneg x g),mass_sum,ENNReal.ofReal_one]

theorem reference_lintegral (q : Graph n → ℝ) {F : Obs n p → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z, F z ∂reference q p) =
      ∑ g, ENNReal.ofReal (q g) * ∫⁻ y, F (g,y) ∂stdGaussian (Data n p) := by
  simp only [reference,lintegral_finsetSum_measure,lintegral_smul_measure,smul_eq_mul]
  refine sum_congr rfl fun g _ => ?_
  rw [lintegral_map hF (show Measurable (Prod.mk g : Data n p → Obs n p) from
    measurable_const.prodMk measurable_id)]

theorem reference_integral {q : Graph n → ℝ} (hq : ∀ g, 0 ≤ q g)
    {F : Obs n p → ℝ} (hF : Measurable F)
    (hi : ∀ g, Integrable (fun y => F (g,y)) (stdGaussian (Data n p))) :
    Integrable F (reference q p) ∧ (∫ z, F z ∂reference q p) =
      ∑ g, q g * ∫ y, F (g,y) ∂stdGaussian (Data n p) := by
  have hm (g : Graph n) : Measurable (Prod.mk g : Data n p → Obs n p) :=
    measurable_const.prodMk measurable_id
  have h (g : Graph n) : Integrable F (ENNReal.ofReal (q g) •
      (stdGaussian (Data n p)).map (Prod.mk g)) :=
    ((integrable_map_measure hF.aestronglyMeasurable (hm g).aemeasurable).mpr (hi g)).smul_measure
      ENNReal.ofReal_ne_top
  refine ⟨integrable_finsetSum_measure.mpr fun g _ => h g,?_⟩
  rw [reference,integral_finsetSum_measure (fun g _ => h g)]
  refine sum_congr rfl fun g _ => ?_
  rw [integral_smul_measure,ENNReal.toReal_ofReal (hq g),smul_eq_mul,
    integral_map (hm g).aemeasurable hF.aestronglyMeasurable]

theorem reference_weight {q : Graph n → ℝ} (hq : ∀ g, 0 ≤ q g)
    {F : Obs n p → ℝ} (hF : Measurable F)
    (hi : ∀ g, Integrable (fun y => F (g,y)) (stdGaussian (Data n p))) :
    Integrable (fun z => q z.1 * F z) (reference 1 p) ∧
    (∫ z, q z.1 * F z ∂reference 1 p) = ∫ z, F z ∂reference q p := by
  have hm : Measurable (fun z : Obs n p => q z.1 * F z) :=
    ((measurable_of_countable q).comp measurable_fst).mul hF
  have hd := reference_integral (q := 1) (fun _ => zero_le_one) hm
    (fun g => (hi g).const_mul (q g))
  refine ⟨hd.1,?_⟩
  rw [hd.2,(reference_integral hq hF hi).2]
  simp only [integral_const_mul,Pi.one_apply,one_mul]

end GraphClustering.LoadingPath
end
