module

public import CubeCalibrate

/-! The conditional three-point laws, including their common marginal. -/

@[expose] public section
noncomputable section
open Finset MeasureTheory Filter Real GraphClustering.Degree GraphClustering.LocalLaw
open scoped Topology ContDiff Classical
namespace GraphClustering.Cube

def prob2 (q r : ℝ) : ℝ := (q - r) / (2 - √2)
def prob (q r : ℝ) : Fin 3 → ℝ :=
  ![1 - q + prob2 q r, q - 2 * prob2 q r, prob2 q r]

def loading (q r : ℝ) : Measure ℝ :=
  ∑ j : Fin 3, ENNReal.ofReal (prob q r j) • Measure.dirac (j.val : ℝ)

theorem sqrt_gap : 0 < 2 - √2 := by
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]

theorem prob_star (j : Fin 3) : prob 1 rStar j = 1/3 := by
  have he : prob2 1 rStar = 1/3 := by
    rw [prob2, div_eq_iff sqrt_gap.ne', rStar]
    ring
  fin_cases j <;> simp [prob, he]
  ring

theorem prob_total (q r : ℝ) : ∑ j, prob q r j = 1 := by
  simp [prob, Fin.sum_univ_three]
  ring

theorem prob_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q r : E → ℝ} {x : E} (hq : ContDiffAt ℝ ∞ q x) (hr : ContDiffAt ℝ ∞ r x) :
    ContDiffAt ℝ ∞ (fun y => prob (q y) (r y)) x := by
  apply contDiffAt_pi.mpr
  intro j
  fin_cases j <;> simp [prob, prob2] <;> fun_prop

variable {q r : ℝ}

theorem loading_prob (h : ∀ j, 0 < prob q r j) : IsProbabilityMeasure (loading q r) := by
  constructor
  simp only [loading, sum_apply, smul_apply, smul_eq_mul,
    measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => (h j).le), prob_total, ENNReal.ofReal_one]

theorem loading_support (q r : ℝ) : ∀ᵐ x ∂loading q r, x ∈ Set.Icc (0:ℝ) 2 := by
  rw [ae_iff, loading, sum_apply]
  refine sum_eq_zero fun j _ => ?_
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (by measurability)]
  have he : (j.val:ℝ) ∈ Set.Icc (0:ℝ) 2 :=
    ⟨by positivity, by exact_mod_cast (show j.val ≤ 2 by omega)⟩
  rw [Set.indicator_of_notMem (by simpa using he : (j.val:ℝ) ∉
    {x | ¬ x ∈ Set.Icc (0:ℝ) 2}), mul_zero]

theorem loading_integral (h : ∀ j, 0 < prob q r j) (g : ℝ → ℝ) :
    (∫ x, g x ∂loading q r) = ∑ j, prob q r j * g j.val := by
  rw [loading, integral_finsetSum_measure]
  · refine sum_congr rfl fun j _ => ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (h j).le, smul_eq_mul]
  · exact fun _ _ => (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top

theorem loading_mean (h : ∀ j, 0 < prob q r j) : (∫ x, x ∂loading q r) = q := by
  rw [loading_integral h (fun x => x)]
  norm_num [Fin.sum_univ_three, prob]
  ring

theorem loading_root (h : ∀ j, 0 < prob q r j) : (∫ x, √x ∂loading q r) = r := by
  rw [loading_integral h Real.sqrt]
  norm_num [Fin.sum_univ_three, prob, prob2]
  have hs := sqrt_gap
  field_simp
  ring

variable {ℓ : ℕ}

/-- All three marginal cell probabilities are affine in the two moments. -/
theorem marginal_cell (P : Population ℓ) (u v : Vec ℓ) (j : Fin 3) :
    (∑ i, P.π i * prob (u i) (v i) j) = prob (expect P u) (expect P v) j := by
  have hp : (∑ i, P.π i * prob2 (u i) (v i)) = prob2 (expect P u) (expect P v) := by
    simp only [prob2, ← mul_div_assoc, mul_sub, ← sum_div, sum_sub_distrib, expect]
  fin_cases j <;>
    simp [prob, mul_add, mul_sub, mul_left_comm (P.π _) 2, sum_add_distrib,
      sum_sub_distrib, ← mul_sum, hp, P.total, expect]

theorem marginal (P : Population ℓ) (u v : Vec ℓ)
    (hp : ∀ i j, 0 < prob (u i) (v i) j) :
    (∑ i, ENNReal.ofReal (P.π i) • loading (u i) (v i)) =
      loading (expect P u) (expect P v) := by
  simp only [loading, Finset.smul_sum, smul_smul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_smul, ← marginal_cell P u v j,
    ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (P.positive i).le (hp i j).le)]
  simp only [ENNReal.ofReal_mul (P.positive _).le]

end GraphClustering.Cube
end
