module

public import GaussianOrderRegression
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Tactic.Ring

/-! Rotate independent Gaussian vectors. The velocity of coordinate i is
orthogonal to coordinate i and positively correlated with all the others. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory
open scoped Classical ENNReal Topology ProbabilityTheory
namespace GraphClustering.GaussianOrder

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω}
variable {X Y : Ω → ι → ℝ} {t : ℝ}

structure Ordered (μ : Measure Ω) (X Y : Ω → ι → ℝ) : Prop where
  left : HasGaussianLaw X μ
  right : HasGaussianLaw Y μ
  indep : IndepFun X Y μ
  xmean : ∀ i, (∫ ω, X ω i ∂μ) = 0
  ymean : ∀ i, (∫ ω, Y ω i ∂μ) = 0
  equal : ∀ i, cov[fun ω => X ω i, fun ω => X ω i; μ] =
    cov[fun ω => Y ω i, fun ω => Y ω i; μ]
  le : ∀ i j, cov[fun ω => X ω i, fun ω => X ω j; μ] ≤
    cov[fun ω => Y ω i, fun ω => Y ω j; μ]

def rotate (t : ℝ) (X Y : Ω → ι → ℝ) (ω : Ω) (i : ι) :=
  cos t * X ω i + sin t * Y ω i

def velocity (t : ℝ) (X Y : Ω → ι → ℝ) (i : ι) (ω : Ω) :=
  -sin t * X ω i + cos t * Y ω i

theorem Ordered.joint (h : Ordered μ X Y) (t : ℝ) (i : ι) :
    HasGaussianLaw (fun ω => (velocity t X Y i ω, rotate t X Y ω)) μ := by
  let L := ContinuousLinearMap.fst ℝ (ι → ℝ) (ι → ℝ)
  let R := ContinuousLinearMap.snd ℝ (ι → ℝ) (ι → ℝ)
  let D := (ContinuousLinearMap.proj i).comp (-sin t • L + cos t • R)
  exact (h.indep.hasGaussianLaw h.left h.right).map_fun (D.prod (cos t • L + sin t • R))

theorem Ordered.rotated (h : Ordered μ X Y) (t : ℝ) :
    HasGaussianLaw (rotate t X Y) μ := by
  let L := ContinuousLinearMap.fst ℝ (ι → ℝ) (ι → ℝ)
  let R := ContinuousLinearMap.snd ℝ (ι → ℝ) (ι → ℝ)
  exact (h.indep.hasGaussianLaw h.left h.right).map_fun (cos t • L + sin t • R)

theorem Ordered.centered (h : Ordered μ X Y) (t : ℝ) (i : ι) :
    (∫ ω, velocity t X Y i ω ∂μ) = 0 := by
  unfold velocity
  rw [integral_add ((coordinate_law h.left i).integrable.const_mul _)
    ((coordinate_law h.right i).integrable.const_mul _),
    integral_const_mul, integral_const_mul, h.xmean, h.ymean, mul_zero, mul_zero, add_zero]

theorem Ordered.cross (h : Ordered μ X Y) (i j : ι) :
    cov[fun ω => X ω i, fun ω => Y ω j; μ] = 0 :=
  (h.indep.comp (measurable_pi_apply i) (measurable_pi_apply j)).covariance_eq_zero
    (coordinate_law h.left i).memLp_two (coordinate_law h.right j).memLp_two

theorem Ordered.velocity_cov (h : Ordered μ X Y) (t : ℝ) (i j : ι) :
    cov[velocity t X Y i, fun ω => rotate t X Y ω j; μ] =
      sin t * cos t * (cov[fun ω => Y ω i, fun ω => Y ω j; μ] -
        cov[fun ω => X ω i, fun ω => X ω j; μ]) := by
  have := h.left.isProbabilityMeasure
  have hx := (coordinate_law h.left i).memLp_two
  have hy := (coordinate_law h.right i).memLp_two
  have hu := (coordinate_law h.left j).memLp_two.const_mul (cos t)
  have hv := (coordinate_law h.right j).memLp_two.const_mul (sin t)
  have hc := covariance_add_left (hx.const_mul (-sin t)) (hy.const_mul (cos t)) (hu.add hv)
  rw [covariance_const_mul_left, covariance_const_mul_left,
    covariance_add_right hx hu hv, covariance_add_right hy hu hv,
    covariance_const_mul_right, covariance_const_mul_right,
    covariance_const_mul_right, covariance_const_mul_right,
    h.cross, covariance_comm (X := fun ω => Y ω i) (Y := fun ω => X ω j), h.cross] at hc
  refine hc.trans ?_
  ring

theorem Ordered.velocity_weight (h : Ordered μ X Y) (ht : t ∈ Set.Icc 0 (π/2)) (i : ι)
    {f : (ι → ℝ) → ℝ} {B : ℝ} (hf : Continuous f) (hb : ∀ z, |f z| ≤ B)
    (hm : ∀ x y : ι → ℝ, x ≤ y → x i = y i → f x ≤ f y) :
    0 ≤ ∫ ω, velocity t X Y i ω * f (rotate t X Y ω) ∂μ := by
  refine regression (h.joint t i) (h.centered t i) i ?_ ?_ hf hb hm
  · rw [h.velocity_cov, h.equal, sub_self, mul_zero]
  intro j
  rw [h.velocity_cov]
  have hs := sin_nonneg_of_nonneg_of_le_pi ht.1 (ht.2.trans (half_le_self pi_pos.le))
  have hc := cos_nonneg_of_mem_Icc (x := t) ⟨(neg_nonpos.mpr pi_div_two_pos.le).trans ht.1, ht.2⟩
  exact mul_nonneg (mul_nonneg hs hc) (sub_nonneg.mpr (h.le i j))

omit [Fintype ι] [MeasurableSpace Ω] in
theorem velocity_bound (t : ℝ) (X Y : Ω → ι → ℝ) (i : ι) (ω : Ω) :
    |velocity t X Y i ω| ≤ |X ω i| + |Y ω i| := by
  unfold velocity
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_neg]
  exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one t))
    (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one t))

omit [Fintype ι] [MeasurableSpace Ω] in
theorem rotate_deriv (t : ℝ) (X Y : Ω → ι → ℝ) (i : ι) (ω : Ω) :
    HasDerivAt (fun u => rotate u X Y ω i) (velocity t X Y i ω) t :=
  ((hasDerivAt_cos t).mul_const (X ω i)).add ((hasDerivAt_sin t).mul_const (Y ω i))

end GraphClustering.GaussianOrder
end
