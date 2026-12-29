module

public import GaussianOrderRotate
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! The cutoffs converge to closed half-lines even at the endpoints. This
avoids both a no-atom assumption and any regularization of the covariance. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory
open scoped Classical ENNReal Topology ProbabilityTheory
namespace GraphClustering.GaussianOrder

variable {ι : Type*} [Fintype ι]

def cutoff (n : ℕ) (a x : ℝ) := exp (-exp (n * (n * (x-a) - 1)))

def slope (n : ℕ) (a x : ℝ) :=
  -((n:ℝ)^2 * (exp (n * (n * (x-a) - 1)) * cutoff n a x))

theorem cutoff_deriv (n : ℕ) (a x : ℝ) :
    HasDerivAt (cutoff n a) (slope n a x) x := by
  have h := (((((hasDerivAt_id' x).sub_const a).const_mul (n:ℝ)).sub_const 1).const_mul
    (n:ℝ)).exp.neg.exp
  convert h using 1
  · rfl
  simp only [slope, cutoff, Pi.neg_apply]
  ring

theorem cutoff_antitone (n : ℕ) (a : ℝ) : Antitone (cutoff n a) := by
  intro x y h
  exact exp_le_exp.mpr (neg_le_neg (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (sub_le_sub_right (mul_le_mul_of_nonneg_left
      (sub_le_sub_right h a) (Nat.cast_nonneg _)) 1) (Nat.cast_nonneg _))))

theorem cutoff_pos (n : ℕ) (a x : ℝ) : 0 ≤ cutoff n a x := (exp_pos _).le

theorem cutoff_le (n : ℕ) (a x : ℝ) : cutoff n a x ≤ 1 :=
  exp_le_one_iff.mpr (neg_nonpos.mpr (exp_pos _).le)

theorem slope_nonpos (n : ℕ) (a x : ℝ) : slope n a x ≤ 0 :=
  neg_nonpos.mpr (mul_nonneg (sq_nonneg _) (mul_nonneg (exp_pos _).le (cutoff_pos _ _ _)))

theorem slope_bound (n : ℕ) (a x : ℝ) : |slope n a x| ≤ (n:ℝ)^2 := by
  rw [abs_of_nonpos (slope_nonpos n a x), slope, neg_neg]
  refine mul_le_of_le_one_right (sq_nonneg _) ?_
  rw [cutoff, exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)]
  exact (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)

theorem cutoff_limit (a x : ℝ) :
    Tendsto (fun n => cutoff n a x) atTop (𝓝 (if x ≤ a then (1:ℝ) else 0)) := by
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  split_ifs with h
  · have he : Tendsto (fun n : ℕ => (n:ℝ) * (n * (x-a) - 1)) atTop atBot := by
      refine tendsto_atBot_mono (f := fun n : ℕ => -(n:ℝ)) ?_
        (tendsto_neg_atTop_atBot.comp hn)
      intro n
      rw [mul_sub, mul_one]
      rw [sub_le_iff_le_add, neg_add_cancel]
      exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
        (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (sub_nonpos.mpr h))
    simpa only [cutoff, Function.comp_apply, neg_zero, exp_zero] using
      (tendsto_exp_atBot.comp he).neg.rexp
  have he := hn.atTop_mul_atTop₀ ((hn.atTop_mul_const (sub_pos.mpr (lt_of_not_ge h))).atTop_add
    (tendsto_const_nhds (x := (-1:ℝ))))
  simpa only [cutoff, sub_eq_add_neg, Function.comp_def] using
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_exp_atTop.comp he))

def box (n : ℕ) (a z : ι → ℝ) := ∏ j, cutoff n (a j) (z j)

def partialSlope (n : ℕ) (a : ι → ℝ) (i : ι) (z : ι → ℝ) :=
  slope n (a i) (z i) * ∏ j ∈ univ.erase i, cutoff n (a j) (z j)

theorem box_continuous (n : ℕ) (a : ι → ℝ) : Continuous (box n a) := by
  unfold box cutoff
  fun_prop

theorem partialSlope_continuous (n : ℕ) (a : ι → ℝ) (i : ι) :
    Continuous (partialSlope n a i) := by
  unfold partialSlope slope cutoff
  fun_prop

theorem box_bound (n : ℕ) (a z : ι → ℝ) : |box n a z| ≤ 1 := by
  unfold box
  rw [abs_of_nonneg (prod_nonneg fun _ _ => cutoff_pos _ _ _)]
  exact prod_le_one₀ (fun _ _ => cutoff_pos _ _ _) (fun _ _ => cutoff_le _ _ _)

theorem partialSlope_bound (n : ℕ) (a : ι → ℝ) (i : ι) (z : ι → ℝ) :
    |partialSlope n a i z| ≤ (n:ℝ)^2 := by
  rw [partialSlope, abs_mul, abs_of_nonneg (prod_nonneg fun _ _ => cutoff_pos _ _ _)]
  exact (mul_le_of_le_one_right (abs_nonneg _)
    (prod_le_one₀ (fun _ _ => cutoff_pos _ _ _) (fun _ _ => cutoff_le _ _ _))).trans
      (slope_bound _ _ _)

theorem partialSlope_mono (n : ℕ) (a : ι → ℝ) (i : ι) (x y : ι → ℝ)
    (h : x ≤ y) (hi : x i = y i) : partialSlope n a i x ≤ partialSlope n a i y := by
  rw [partialSlope, partialSlope, hi]
  exact mul_le_mul_of_nonpos_left (prod_le_prod₀ (fun _ _ => cutoff_pos _ _ _)
    (fun j _ => cutoff_antitone n (a j) (h j))) (slope_nonpos _ _ _)

theorem box_limit (a z : ι → ℝ) :
    Tendsto (fun n => box n a z) atTop (𝓝 (if ∀ i, z i ≤ a i then (1:ℝ) else 0)) := by
  have h := tendsto_finsetProd (f := fun i n => cutoff n (a i) (z i))
    (a := fun i => if z i ≤ a i then (1:ℝ) else 0) univ (fun _ _ => cutoff_limit _ _)
  convert h using 2
  · rfl
  split_ifs with hz
  · exact (prod_eq_one fun i _ => ite_eq_left (hz i)).symm
  obtain ⟨i,hi⟩ := not_forall.mp hz
  exact (prod_eq_zero (mem_univ i) (ite_eq_right hi)).symm

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Z : Ω → ι → ℝ}

theorem box_measurable (hz : AEMeasurable Z μ) (n : ℕ) (a : ι → ℝ) :
    AEStronglyMeasurable (fun ω => box n a (Z ω)) μ :=
  ((box_continuous n a).measurable.comp_aemeasurable hz).aestronglyMeasurable

theorem box_integrable [IsFiniteMeasure μ] (hz : AEMeasurable Z μ) (n : ℕ) (a : ι → ℝ) :
    Integrable (fun ω => box n a (Z ω)) μ :=
  (integrable_const (1:ℝ)).mono' (box_measurable hz n a) (.of_forall fun ω => by
    rw [Real.norm_eq_abs]
    exact box_bound _ _ _)

theorem box_probability [IsFiniteMeasure μ] (hz : AEMeasurable Z μ) (a : ι → ℝ) :
    Tendsto (fun n => ∫ ω, box n a (Z ω) ∂μ) atTop (𝓝 (μ.real {ω | ∀ i, Z ω i ≤ a i})) := by
  let E := {ω | ∀ i, Z ω i ≤ a i}
  have hm : NullMeasurableSet E μ := by
    apply hz.nullMeasurableSet_preimage (s := {z | ∀ i, z i ≤ a i})
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => (measurable_pi_apply i) measurableSet_Iic
  have hi : (∫ ω, E.indicator (fun _ => (1:ℝ)) ω ∂μ) = μ.real E := by
    rw [integral_indicator₀ hm, setIntegral_const, smul_eq_mul, mul_one]
  change Tendsto _ _ (𝓝 (μ.real E))
  rw [← hi]
  apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
    (fun n => box_measurable hz n a) (integrable_const _)
  · exact fun n => .of_forall fun ω => by rw [Real.norm_eq_abs]; exact box_bound _ _ _
  refine .of_forall fun ω => ?_
  simpa only [E, Set.indicator, Set.mem_ofPred_eq] using box_limit a (Z ω)

end GraphClustering.GaussianOrder
end
