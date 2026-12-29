module

public import GaussianOrderCutoff
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Differentiate the smooth rectangle probabilities along the Gaussian rotation.
Each coordinate contributes a nonnegative derivative by scalar regression. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory
open scoped Classical ENNReal Topology ProbabilityTheory
namespace GraphClustering.GaussianOrder

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω}
variable {X Y : Ω → ι → ℝ}

def changeRate (n : ℕ) (a : ι → ℝ) (X Y : Ω → ι → ℝ) (t : ℝ) (ω : Ω) :=
  ∑ i, velocity t X Y i ω * partialSlope n a i (rotate t X Y ω)

omit [MeasurableSpace Ω] in
theorem changeRate_deriv (n : ℕ) (a : ι → ℝ) (X Y : Ω → ι → ℝ) (t : ℝ) (ω : Ω) :
    HasDerivAt (fun u => box n a (rotate u X Y ω)) (changeRate n a X Y t ω) t := by
  have hd (i : ι) : HasDerivAt (fun u => cutoff n (a i) (rotate u X Y ω i))
      (slope n (a i) (rotate t X Y ω i) * velocity t X Y i ω) t :=
    (cutoff_deriv _ _ _).comp t (rotate_deriv t X Y i ω)
  convert HasDerivAt.fun_finsetProd (u := univ)
    (f := fun i u => cutoff n (a i) (rotate u X Y ω i)) (fun i _ => hd i) using 1
  · rfl
  unfold changeRate partialSlope
  refine sum_congr rfl fun i _ => ?_
  rw [smul_eq_mul]
  ring

omit [MeasurableSpace Ω] in
theorem changeRate_bound (n : ℕ) (a : ι → ℝ) (X Y : Ω → ι → ℝ) (t : ℝ) (ω : Ω) :
    ‖changeRate n a X Y t ω‖ ≤ ∑ i, (|X ω i| + |Y ω i|) * (n:ℝ)^2 := by
  rw [changeRate, Real.norm_eq_abs]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul (velocity_bound _ _ _ _ _) (partialSlope_bound _ _ _ _)
    (abs_nonneg _) (add_nonneg (abs_nonneg _) (abs_nonneg _))

theorem Ordered.component_integrable (h : Ordered μ X Y) (n : ℕ) (a : ι → ℝ) (t : ℝ) (i : ι) :
    Integrable (fun ω => velocity t X Y i ω * partialSlope n a i (rotate t X Y ω)) μ :=
  integrable_weight (h.joint t i).fst.integrable (h.rotated t).aemeasurable
    (partialSlope_continuous n a i) (partialSlope_bound n a i)

theorem Ordered.deriv (h : Ordered μ X Y) (n : ℕ) (a : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun u => ∫ ω, box n a (rotate u X Y ω) ∂μ)
      (∫ ω, changeRate n a X Y t ω ∂μ) t := by
  have := h.left.isProbabilityMeasure
  have hd : Integrable (changeRate n a X Y t) μ :=
    integrable_finsetSum univ fun i _ => h.component_integrable n a t i
  have hb : Integrable (fun ω => ∑ i, (|X ω i| + |Y ω i|) * (n:ℝ)^2) μ :=
    integrable_finsetSum univ fun i _ =>
      ((coordinate_law h.left i).integrable.abs.add
        (coordinate_law h.right i).integrable.abs).mul_const _
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Set.univ)
    (F := fun u ω => box n a (rotate u X Y ω)) (F' := changeRate n a X Y)
    univ_mem (.of_forall fun u => box_measurable (h.rotated u).aemeasurable _ _)
    (box_integrable (h.rotated t).aemeasurable _ _) hd.aestronglyMeasurable
    (.of_forall fun ω u _ => changeRate_bound _ _ _ _ _ _) hb
    (.of_forall fun ω u _ => changeRate_deriv _ _ _ _ _ _)).2

theorem Ordered.monotone (h : Ordered μ X Y) (n : ℕ) (a : ι → ℝ) :
    MonotoneOn (fun u => ∫ ω, box n a (rotate u X Y ω) ∂μ) (Set.Icc 0 (π/2)) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    (f' := fun t => ∫ ω, changeRate n a X Y t ω ∂μ)
    (fun t _ => (h.deriv n a t).continuousAt.continuousWithinAt)
    (fun t _ => (h.deriv n a t).hasDerivWithinAt)
  intro t ht
  unfold changeRate
  rw [integral_finsetSum univ (fun i _ => h.component_integrable n a t i)]
  exact sum_nonneg fun i _ => h.velocity_weight (interior_subset ht) i
    (partialSlope_continuous n a i) (partialSlope_bound n a i) (partialSlope_mono n a i)

theorem Ordered.smooth (h : Ordered μ X Y) (n : ℕ) (a : ι → ℝ) :
    (∫ ω, box n a (X ω) ∂μ) ≤ ∫ ω, box n a (Y ω) ∂μ := by
  have he := h.monotone n a (Set.left_mem_Icc.mpr pi_div_two_pos.le)
    (Set.right_mem_Icc.mpr pi_div_two_pos.le) pi_div_two_pos.le
  have hx : rotate 0 X Y = X := by
    funext ω i
    simp [rotate]
  have hy : rotate (π/2) X Y = Y := by
    funext ω i
    simp [rotate]
  simpa only [hx, hy] using he

theorem Ordered.rectangle (h : Ordered μ X Y) (a : ι → ℝ) :
    μ.real {ω | ∀ i, X ω i ≤ a i} ≤ μ.real {ω | ∀ i, Y ω i ≤ a i} := by
  have := h.left.isProbabilityMeasure
  exact le_of_tendsto_of_tendsto' (box_probability h.left.aemeasurable a)
    (box_probability h.right.aemeasurable a) (fun n => h.smooth n a)

end GraphClustering.GaussianOrder
end
