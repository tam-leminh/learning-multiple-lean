module

public import ReflectionNormal
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-! Independent increments for the forward and reversed Brownian paths. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Reflection


variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {X W : ℝ≥0 → Ω → ℝ} {T s t : ℝ≥0} {n k j : ℕ} {a b : ℝ}


theorem positive_increment (h : IsPreBrownianReal W P) (hne : s ≠ t) :
    2 * P {ω | 0 < W s ω - W t ω} = 1 := by
  refine gaussian_fair ?_ (h.hasLaw_sub s t)
  rw [ne_eq,nnDist_eq_zero]
  exact fun he => hne (NNReal.coe_injective he)

theorem forward (h : IsBrownianReal W P) (hT : 0 < T) : Segment W P T := by
  refine ⟨hT,h.aemeasurable,h.cont.mono fun ω hc => hc.continuousOn,
    h.eval_zero_ae_eq_zero,?_,fun t ht => positive_increment h.toIsPreBrownianReal ht.ne'⟩
  intro t ht
  have hi := (h.indepFun_shift t).symm.comp measurable_id (measurable_pi_apply (T-t))
  unfold past
  simpa only [Function.comp_def,Function.eval,add_tsub_cancel_of_le ht.le,id_eq,
    Pi.sub_def] using hi

theorem brownian_max (h : IsBrownianReal W P) (hT : 0 < T) :
    HasLaw (peak W T) (folded T) P := by
  let _ := h.isGaussianProcess.isProbabilityMeasure
  exact (forward h hT).law (h.hasLaw_eval T)

def back (W : ℝ≥0 → Ω → ℝ) (T t : ℝ≥0) (ω : Ω) := W (T-t) ω - W T ω

omit [MeasurableSpace Ω] in
theorem reversed_end (W : ℝ≥0 → Ω → ℝ) (T t : ℝ≥0) :
    back W T T - back W T t = W 0 - W (T-t) := by
  ext ω
  simp [back]

theorem reversed_indep (h : IsPreBrownianReal W P) (T t : ℝ≥0) :
    IndepFun (past (back W T) t) (back W T T - back W T t) P := by
  let s := T-t
  let φ := fun w : ℝ≥0 → ℝ => fun j : Set.Iic t => w ((T-j)-s) - w (T-s)
  let ψ := fun w : Set.Iic s → ℝ => w ⟨0,Set.mem_Iic.mpr bot_le⟩ -
    w ⟨s,Set.mem_Iic.mpr le_rfl⟩
  have hm : Measurable φ := Measurable.of_eval fun _ =>
    (measurable_pi_apply _).sub (measurable_pi_apply _)
  have hm' : Measurable ψ := (measurable_pi_apply _).sub (measurable_pi_apply _)
  rw [reversed_end]
  refine ((h.indepFun_shift s).comp hm hm').congr (Eventually.of_forall fun ω => ?_) .rfl
  ext j
  have hj : s ≤ T-j := tsub_le_tsub_left (Set.mem_Iic.mp j.2) T
  simp only [Function.comp_apply,φ,add_tsub_cancel_of_le hj,
    add_tsub_cancel_of_le (show s ≤ T from tsub_le_self),past,back]
  ring

theorem backward (h : IsBrownianReal W P) (hT : 0 < T) : Segment (back W T) P T := by
  refine ⟨hT,fun t => (h.aemeasurable _).sub (h.aemeasurable _),?_,
    Eventually.of_forall (by simp [back]),fun t _ => reversed_indep h.toIsPreBrownianReal T t,?_⟩
  · filter_upwards [h.cont] with ω hω
    exact ((hω.comp (continuous_const.sub continuous_id)).sub continuous_const).continuousOn
  · intro t ht
    change 2 * P {ω | 0 < (back W T T - back W T t) ω} = 1
    rw [reversed_end]
    exact positive_increment h.toIsPreBrownianReal (tsub_pos_of_lt ht).ne

theorem back_max (h : IsBrownianReal W P) (hT : 0 < T) :
    HasLaw (peak (back W T) T) (folded T) P := by
  let _ := h.isGaussianProcess.isProbabilityMeasure
  apply (backward h hT).law
  rw [show back W T T = W 0 - W T from by ext; simp [back]]
  have hh := h.hasLaw_sub 0 T
  convert hh using 2
  ext
  simp

end GraphClustering.Reflection
end
