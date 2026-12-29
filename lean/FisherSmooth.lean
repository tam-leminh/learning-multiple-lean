module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! An integrated Hellinger bound from smooth nonnegative densities. A pointwise
Taylor estimate avoids differentiating the square root at zeros. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Set MeasureTheory Real
open scoped Topology ContDiff Classical
namespace GraphClustering.LoadingPath

variable {r B M C s t : ℝ} {g : ℝ → ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def fisherConst (r B : ℝ) : ℝ :=
  1 + ((1 + B) + (4*r)*(1 + B)) + (1 + B)/r

theorem fisherConst_pos (hr : 0 < r) (hB : 0 < B) : 0 < fisherConst r B := by
  unfold fisherConst
  positivity

theorem Fisher.smooth (h : ContDiffAt ℝ ∞ g t) (k : ℕ) :
    ContDiffAt ℝ ∞ (iteratedDeriv k g) t := by
  induction k with
  | zero => rwa [iteratedDeriv_zero]
  | succ k ih =>
    rw [iteratedDeriv_succ]
    exact ih.derivWithin le_rfl

theorem Fisher.first (hs : ∀ x ∈ Icc (-2*r) (2*r), ContDiffAt ℝ ∞ g x)
    (hm : ∀ x ∈ Icc (-2*r) (2*r), |iteratedDeriv 2 g x| ≤ M)
    (ht : t ∈ Icc (-2*r) (2*r)) (hu : s ∈ Icc (-2*r) (2*r)) :
    |deriv g s - deriv g t| ≤ M * |s-t| := by
  have hd (x) (hx : x ∈ Icc (-2*r) (2*r)) : DifferentiableAt ℝ (deriv g) x :=
    ((hs x hx).derivWithin (m := ∞) le_rfl).differentiableAt (by simp)
  have hb (x) (hx : x ∈ Icc (-2*r) (2*r)) : ‖deriv (deriv g) x‖ ≤ M := by
    simpa only [iteratedDeriv_succ,iteratedDeriv_zero,Real.norm_eq_abs]
      using hm x hx
  simpa only [Real.norm_eq_abs] using
    (convex_Icc (-2*r) (2*r)).norm_image_sub_le_of_norm_deriv_le hd hb ht hu

theorem Fisher.taylor (hs : ∀ x ∈ Icc (-2*r) (2*r), ContDiffAt ℝ ∞ g x)
    (hM : 0 ≤ M) (hm : ∀ x ∈ Icc (-2*r) (2*r), |iteratedDeriv 2 g x| ≤ M)
    (ht : t ∈ Icc (-2*r) (2*r)) (hu : s ∈ Icc (-2*r) (2*r)) :
    g s ≤ g t + deriv g t * (s-t) + M * (s-t)^2 := by
  have hi := uIcc_subset_Icc ht hu
  have hd (x) (hx : x ∈ uIcc t s) :
      HasDerivWithinAt (fun y => g y - deriv g t * y)
        (deriv g x - deriv g t) (uIcc t s) x := by
    have h := ((hs x (hi hx)).differentiableAt (by simp)).hasDerivAt
    simpa only [mul_one] using! (h.sub ((hasDerivAt_id' x).const_mul (deriv g t))).hasDerivWithinAt
  have hb (x) (hx : x ∈ uIcc t s) : ‖deriv g x - deriv g t‖ ≤ M * |s-t| := by
    rw [Real.norm_eq_abs]
    exact (Fisher.first hs hm ht (hi hx)).trans
      (mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc hx) hM)
  have hC : Convex ℝ (uIcc t s) := convex_Icc _ _
  have he := hC.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun x => deriv g x - deriv g t) hd hb left_mem_uIcc right_mem_uIcc
  rw [Real.norm_eq_abs,Real.norm_eq_abs,mul_assoc,← sq,sq_abs] at he
  linarith only [(le_abs_self _).trans he]

theorem Fisher.inside (hr : 0 < r) (h : s ∈ Icc (-r) r) : s ∈ Icc (-2*r) (2*r) :=
  ⟨by linarith [h.1],by linarith [h.2]⟩

/-- The bound holds also at an interior zero, where it forces the derivative
to vanish. The backward Taylor step stays within the enlarged interval. -/
theorem Fisher.score (hr : 0 < r)
    (hpos : ∀ x ∈ Icc (-2*r) (2*r), 0 ≤ g x)
    (hs : ∀ x ∈ Icc (-2*r) (2*r), ContDiffAt ℝ ∞ g x)
    (hC : 0 < C) (hm : ∀ x ∈ Icc (-2*r) (2*r), |iteratedDeriv 2 g x| ≤ C)
    (hd : |deriv g 0| ≤ C*r) (ht : t ∈ Icc (-r) r) :
    deriv g t ^ 2 ≤ 4*C*g t := by
  have ht' := Fisher.inside hr ht
  have h₀ : (0:ℝ) ∈ Icc (-2*r) (2*r) := ⟨by linarith,by linarith⟩
  have hder : |deriv g t - deriv g 0| ≤ C*r := by
    refine (Fisher.first hs hm h₀ ht').trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    rw [sub_zero]
    exact abs_le.mpr ht
  have hstep : |deriv g t / (2*C)| ≤ r := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 2*C),div_le_iff₀ (by positivity)]
    linarith only [abs_sub_abs_le_abs_sub (deriv g t) (deriv g 0),hder,hd]
  have hu : t - deriv g t / (2*C) ∈ Icc (-2*r) (2*r) := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp hstep
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have h := (hpos _ hu).trans (Fisher.taylor hs hC.le hm ht' hu)
  field_simp at h
  linarith only [h]

theorem Fisher.sqrt_step (hr : 0 < r)
    (hpos : ∀ x ∈ Icc (-2*r) (2*r), 0 ≤ g x)
    (hs : ∀ x ∈ Icc (-2*r) (2*r), ContDiffAt ℝ ∞ g x)
    (hC : 0 < C) (hm : ∀ x ∈ Icc (-2*r) (2*r), |iteratedDeriv 2 g x| ≤ C)
    (hd : |deriv g 0| ≤ C*r) (ht : t ∈ Icc (-r) r) (hu : s ∈ Icc (-r) r) :
    √(g s) - √(g t) ≤ √C * |s-t| := by
  have ht' := Fisher.inside hr ht
  have hgt := hpos _ ht'
  have hd' : |deriv g t| ≤ 2 * √C * √(g t) := by
    rw [← sqrt_sq_eq_abs]
    apply sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow,mul_pow,sq_sqrt hgt,sq_sqrt hC.le]
    exact (Fisher.score hr hpos hs hC hm hd ht).trans_eq (by ring)
  rw [sub_le_iff_le_add]
  refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
  refine (Fisher.taylor hs hC.le hm ht' (Fisher.inside hr hu)).trans ?_
  have hc := mul_le_mul_of_nonneg_right hd' (abs_nonneg (s-t))
  rw [← abs_mul] at hc
  rw [add_sq,mul_pow,sq_sqrt hgt,sq_sqrt hC.le,sq_abs]
  linarith only [(le_abs_self _).trans hc]

theorem Fisher.square (hr : 0 < r)
    (hpos : ∀ x ∈ Icc (-2*r) (2*r), 0 ≤ g x)
    (hs : ∀ x ∈ Icc (-2*r) (2*r), ContDiffAt ℝ ∞ g x)
    (hC : 0 < C) (hm : ∀ x ∈ Icc (-2*r) (2*r), |iteratedDeriv 2 g x| ≤ C)
    (hd : |deriv g 0| ≤ C*r) (hu : s ∈ Icc (-r) r) (ht : t ∈ Icc (-r) r) :
    (√(g s) - √(g t))^2 ≤ C * (s-t)^2 := by
  have he : |√(g s) - √(g t)| ≤ √C * |s-t| := by
    rw [abs_sub_le_iff]
    exact ⟨Fisher.sqrt_step hr hpos hs hC hm hd ht hu,
      by rw [abs_sub_comm s t]; exact Fisher.sqrt_step hr hpos hs hC hm hd hu ht⟩
  simpa only [mul_pow,sq_abs,sq_sqrt hC.le] using
    pow_le_pow_left₀ (abs_nonneg _) he 2

/-- Control the curvature on the whole interval using a single value and
the integral of the absolute third derivative. -/
theorem Fisher.curvature (hr : 0 < r)
    (hs : ∀ x ∈ Icc (-2*r) (2*r), ContDiffAt ℝ ∞ g x)
    (ht : t ∈ Icc (-2*r) (2*r)) :
    |iteratedDeriv 2 g t| ≤ |iteratedDeriv 2 g 0| +
      ∫ x in Icc (-2*r) (2*r), |iteratedDeriv 3 g x| := by
  have h₀ : (0:ℝ) ∈ Icc (-2*r) (2*r) := ⟨by linarith,by linarith⟩
  have hi := uIcc_subset_Icc h₀ ht
  have hd (x) (hx : x ∈ uIcc 0 t) : DifferentiableAt ℝ (iteratedDeriv 2 g) x :=
    (Fisher.smooth (hs _ (hi hx)) 2).differentiableAt (by simp)
  have hc : ContinuousOn (iteratedDeriv 3 g) (Icc (-2*r) (2*r)) :=
    fun x hx => (Fisher.smooth (hs x hx) 3).continuousAt.continuousWithinAt
  have hI : ∫ x in (0:ℝ)..t, iteratedDeriv 3 g x =
      iteratedDeriv 2 g t - iteratedDeriv 2 g 0 := by
    rw [show iteratedDeriv 3 g = deriv (iteratedDeriv 2 g) from iteratedDeriv_succ]
    apply intervalIntegral.integral_deriv_eq_sub hd
    rw [← iteratedDeriv_succ]
    exact (hc.mono hi).intervalIntegrable
  have ht' := abs_sub_abs_le_abs_sub (iteratedDeriv 2 g t) (iteratedDeriv 2 g 0)
  rw [← hI,← Real.norm_eq_abs (∫ x in (0:ℝ)..t, iteratedDeriv 3 g x)] at ht'
  refine sub_le_iff_le_add'.mp (ht'.trans
    (intervalIntegral.norm_integral_le_integral_norm_uIoc.trans ?_))
  simp only [Real.norm_eq_abs]
  exact setIntegral_mono_set hc.abs.integrableOn_Icc
    (Filter.Eventually.of_forall fun _ => abs_nonneg _)
    (Filter.Eventually.of_forall fun _ hx => hi (uIoc_subset_uIcc hx))

def Fisher.envelope (r : ℝ) (g : ℝ → ℝ) :=
  1 + (|iteratedDeriv 2 g 0| + ∫ x in Icc (-2*r) (2*r), |iteratedDeriv 3 g x|) +
    |iteratedDeriv 1 g 0|/r

theorem Fisher.point (hr : 0 < r)
    (hpos : ∀ x ∈ Icc (-2*r) (2*r), 0 ≤ g x)
    (hs : ∀ x ∈ Icc (-2*r) (2*r), ContDiffAt ℝ ∞ g x)
    (hu : s ∈ Icc (-r) r) (ht : t ∈ Icc (-r) r) :
    (√(g s) - √(g t))^2 ≤ Fisher.envelope r g * (s-t)^2 := by
  have ha : 0 ≤ ∫ x in Icc (-2*r) (2*r), |iteratedDeriv 3 g x| :=
    integral_nonneg fun _ => abs_nonneg _
  refine Fisher.square hr hpos hs ?_ ?_ ?_ hu ht
  · unfold Fisher.envelope
    positivity
  · intro x hx
    refine (Fisher.curvature hr hs hx).trans ?_
    unfold Fisher.envelope
    linarith only [div_nonneg (abs_nonneg (iteratedDeriv 1 g 0)) hr.le]
  rw [← div_le_iff₀ hr,Fisher.envelope,iteratedDeriv_one]
  exact le_add_of_nonneg_left (by positivity)

theorem Fisher.abs_mean {f : Ω → ℝ} (hm : Measurable f)
    (hb : Integrable (fun z => f z ^ 2) μ ∧ (∫ z, f z ^ 2 ∂μ) ≤ B) :
    Integrable (fun z => |f z|) μ ∧ (∫ z, |f z| ∂μ) ≤ 1 + B := by
  have hi := (integrable_const (1:ℝ)).add hb.1
  have hle (z : Ω) : |f z| ≤ 1 + f z ^ 2 := by
    nlinarith only [sq_nonneg (|f z| - 1),sq_abs (f z),sq_nonneg (f z)]
  constructor
  · apply hi.mono' (continuous_abs.measurable.comp hm).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, Function.comp_apply, abs_abs]
      exact hle z
  refine le_trans (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ =>
    abs_nonneg _) hi (Filter.Eventually.of_forall hle)) ?_
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) hb.1]
  simpa using add_le_add (le_refl (1:ℝ)) hb.2

/-- Joint measurability follows by extending the continuous parameter paths
to the real line by projection onto the interval. -/
theorem Fisher.mean_integral (hr : 0 < r) (hB : 0 < B) (f : ℝ → Ω → ℝ)
    (hc : ∀ z, ContinuousOn (fun x => f x z) (Icc (-2*r) (2*r)))
    (hm : ∀ x ∈ Icc (-2*r) (2*r), Measurable (f x))
    (hb : ∀ x ∈ Icc (-2*r) (2*r),
      Integrable (fun z => f x z ^ 2) μ ∧ (∫ z, f x z ^ 2 ∂μ) ≤ B) :
    Integrable (fun z => ∫ x in Icc (-2*r) (2*r), |f x z|) μ ∧
    (∫ z, (∫ x in Icc (-2*r) (2*r), |f x z|) ∂μ) ≤ (4*r)*(1+B) := by
  have hp : -2*r ≤ 2*r := by linarith
  let p (x : ℝ) := (projIcc _ _ hp x : ℝ)
  have hpm (x : ℝ) : p x ∈ Icc (-2*r) (2*r) := (projIcc _ _ hp x).property
  let F (x : ℝ) (z : Ω) := |f (p x) z|
  have hF : Measurable (Function.uncurry F) :=
    measurable_uncurry_of_continuous_of_measurable (fun z =>
      ((hc z).comp_continuous (continuous_subtypeVal.comp continuous_projIcc) hpm).abs)
      (fun x => continuous_abs.measurable.comp (hm _ (hpm x)))
  have hI (x : ℝ) : Integrable (F x) μ ∧ (∫ z, F x z ∂μ) ≤ 1 + B :=
    Fisher.abs_mean (hm _ (hpm x)) (hb _ (hpm x))
  have hN (x : ℝ) (z : Ω) : 0 ≤ F x z := abs_nonneg _
  let ν := volume.restrict (Icc (-2*r) (2*r))
  have hi : Integrable (Function.uncurry F) (ν.prod μ) := by
    refine (integrable_prod_iff hF.aestronglyMeasurable).mpr ⟨
      Filter.Eventually.of_forall fun x => (hI x).1,?_⟩
    simp only [Function.uncurry_apply_pair,Real.norm_eq_abs,abs_of_nonneg (hN _ _)]
    refine (integrable_const (1+B)).mono'
      hF.stronglyMeasurable.integral_prod_right.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs,abs_le]
    exact ⟨(neg_nonpos.mpr (by positivity : 0 ≤ 1+B)).trans
      (integral_nonneg (hN x)),(hI x).2⟩
  have he : (fun z => ∫ x in Icc (-2*r) (2*r), |f x z|) =
      (fun z => ∫ x, F x z ∂ν) := by
    funext z
    refine setIntegral_congr_fun measurableSet_Icc ?_
    intro x hx
    simp only [F,p,projIcc_of_mem hp hx]
  rw [he]
  refine ⟨hi.integral_prod_right,?_⟩
  rw [← integral_integral_swap hi]
  refine (integral_mono hi.integral_prod_left (integrable_const (1+B))
    (fun x => (hI x).2)).trans_eq ?_
  unfold ν
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Icc,max_eq_left (by linarith)]
  ring

theorem Fisher.mean_envelope (hr : 0 < r) (hB : 0 < B) (f : ℝ → Ω → ℝ)
    (hs : ∀ z, ∀ t ∈ Icc (-2*r) (2*r), ContDiffAt ℝ ∞ (fun x => f x z) t)
    (hmeas : ∀ k : ℕ, k ≤ 3 → ∀ t ∈ Icc (-2*r) (2*r),
      Measurable (fun z => iteratedDeriv k (fun x => f x z) t))
    (hbound : ∀ k : ℕ, k ≤ 3 → ∀ t ∈ Icc (-2*r) (2*r),
      Integrable (fun z => (iteratedDeriv k (fun x => f x z) t)^2) μ ∧
      (∫ z, (iteratedDeriv k (fun x => f x z) t)^2 ∂μ) ≤ B) :
    Integrable (fun z => Fisher.envelope r (fun x => f x z)) μ ∧
    (∫ z, Fisher.envelope r (fun x => f x z) ∂μ) ≤ fisherConst r B := by
  have h₀ : (0:ℝ) ∈ Icc (-2*r) (2*r) := ⟨by linarith,by linarith⟩
  have h₁ := Fisher.abs_mean (hmeas 1 (by decide) 0 h₀) (hbound 1 (by decide) 0 h₀)
  have h₂ := Fisher.abs_mean (hmeas 2 (by decide) 0 h₀) (hbound 2 (by decide) 0 h₀)
  have h₃ := Fisher.mean_integral hr hB
    (fun t z => iteratedDeriv 3 (fun x => f x z) t)
    (fun z t ht => (Fisher.smooth (hs z t ht) 3).continuousAt.continuousWithinAt)
    (hmeas 3 le_rfl) (hbound 3 le_rfl)
  have hi := (integrable_const (1:ℝ)).add (h₂.1.add h₃.1)
  refine ⟨hi.add (h₁.1.div_const r),?_⟩
  unfold Fisher.envelope fisherConst
  erw [integral_add hi (h₁.1.div_const r),integral_add (integrable_const _) (h₂.1.add h₃.1),
    integral_add h₂.1 h₃.1,integral_div,integral_const]
  simpa using add_le_add (add_le_add (le_refl (1:ℝ)) (add_le_add h₂.2 h₃.2))
    (div_le_div_of_nonneg_right h₁.2 hr.le)

/-- A uniform Hellinger bound for one copy. Smoothness is pointwise in
the observation, and all moment and measurability assumptions are imposed
one parameter value at a time. No strict positivity or support condition
is needed. -/
theorem sqrt_lipschitz (hr : 0 < r) (hB : 0 < B) (f : ℝ → Ω → ℝ)
    (hpos : ∀ t ∈ Icc (-2*r) (2*r), ∀ z, 0 ≤ f t z)
    (hs : ∀ z, ∀ t ∈ Icc (-2*r) (2*r), ContDiffAt ℝ ∞ (fun x => f x z) t)
    (hmeas : ∀ k : ℕ, k ≤ 3 → ∀ t ∈ Icc (-2*r) (2*r),
      Measurable (fun z => iteratedDeriv k (fun x => f x z) t))
    (hbound : ∀ k : ℕ, k ≤ 3 → ∀ t ∈ Icc (-2*r) (2*r),
      Integrable (fun z => (iteratedDeriv k (fun x => f x z) t)^2) μ ∧
      (∫ z, (iteratedDeriv k (fun x => f x z) t)^2 ∂μ) ≤ B)
    {s t : ℝ} (hs' : s ∈ Icc (-r) r) (ht' : t ∈ Icc (-r) r) :
    (∫ z, (√(f s z) - √(f t z))^2 ∂μ) ≤ fisherConst r B * (s-t)^2 := by
  obtain ⟨hi,he⟩ := Fisher.mean_envelope hr hB f hs hmeas hbound
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ =>
    sq_nonneg _) (hi.mul_const ((s-t)^2)) ?_).trans ?_
  · exact Filter.Eventually.of_forall fun z =>
      Fisher.point hr (fun x hx => hpos x hx z) (hs z) hs' ht'
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right he (sq_nonneg _)

end GraphClustering.LoadingPath
end
