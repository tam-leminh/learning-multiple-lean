module

public import MatrixGeo

/-! The arc and rectangle for the lower bound in Appendix H. The coordinates are
√6 times the orthonormal coordinates of the paper, so the radius in that basis is 1/√6. -/

@[expose] public section
noncomputable section
open Finset Real MeasureTheory GraphClustering.Three
open scoped Classical
namespace GraphClustering.MatrixGeo

def variances (t u : ℝ) : Triple :=
  ![1 + t/2 + (u / √3)/2, 1 - t/2 + (u / √3)/2, 1 - u / √3]

theorem variances_interior {t u : ℝ} (ht : |t| ≤ 1/2) (hu : |u| ≤ 1)
    (i : GroupIndex) : 0 < variances t u i ∧ variances t u i < 2 := by
  have hs : 3 / 2 < √(3:ℝ) := by norm_num [Real.lt_sqrt]
  have he : |u / √3| < 2 / 3 := by
    rw [abs_div, abs_of_nonneg (sqrt_nonneg _), div_lt_iff₀ (by positivity)]
    linarith
  rw [abs_lt] at he
  rw [abs_le] at ht
  fin_cases i <;> norm_num [variances] <;> constructor <;> linarith

theorem variances_norm (t u : ℝ) :
    ∑ i, variances t u i ^ 2 = 3 * (1 + (t^2 + u^2) / 6) := by
  have h : (u / √3)^2 = u^2/3 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
  simp [Fin.sum_univ_three, variances]
  linear_combination (3 / 2) * h

def point (t u : ℝ) (ht : |t| ≤ 1/2) (hu : |u| ≤ 1) : Law where
  q := variances t u
  ν := 1 / √(1 + (t^2 + u^2) / 6)
  lower i := (variances_interior ht hu i).1.le
  upper i := (variances_interior ht hu i).2.le
  mean := by simp [variances, Fin.sum_univ_three]; ring
  positive := by positivity
  boundary := by
    rw [variances_norm, div_pow, Real.sq_sqrt (by positivity)]
    field_simp

theorem point_target (t u : ℝ) (ht : |t| ≤ 1/2) (hu : |u| ≤ 1) :
    (point t u ht hu).target = t := by
  simp [point, Law.target, variances]

theorem point_vertical (t u : ℝ) (ht : |t| ≤ 1/2) (hu : |u| ≤ 1) :
    vertical (point t u ht hu) = u := by
  simp [point, vertical, variances]
  field_simp

/-- Extend both parametrizations to all real inputs while staying strictly interior. -/
def clip (t : ℝ) := max (-(1/2)) (min t (1/2))

theorem clip_le (t : ℝ) : |clip t| ≤ 1/2 :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩

theorem clip_eq {t : ℝ} (h : |t| ≤ 1/2) : clip t = t := by
  rw [clip, min_eq_left (abs_le.mp h).2, max_eq_right (abs_le.mp h).1]

theorem clip_continuous : Continuous clip := by unfold clip; fun_prop

def arcHeight (t : ℝ) := √(1 - clip t ^ 2)

theorem arcHeight_le (t : ℝ) : |arcHeight t| ≤ 1 := by
  unfold arcHeight
  rw [abs_of_nonneg (sqrt_nonneg _), Real.sqrt_le_iff]
  exact ⟨zero_le_one, by nlinarith [sq_nonneg (clip t)]⟩

theorem arc_radius (t : ℝ) : clip t ^ 2 + arcHeight t ^ 2 = 1 := by
  have h := sq_le_sq.mpr ((clip_le t).trans (by norm_num : (1:ℝ)/2 ≤ |1|))
  rw [arcHeight, Real.sq_sqrt (by linarith)]
  ring

def arc (t : ℝ) : Law := point (clip t) (arcHeight t) (clip_le t) (arcHeight_le t)

def rectangle (x : ℝ × ℝ) : Law :=
  point (clip x.1) (clip x.2) (clip_le x.1) ((clip_le x.2).trans (by norm_num))

def arcStrength := 1 / √(7/6 : ℝ)

theorem arc_known (t : ℝ) : (arc t).ν = arcStrength := by
  change 1 / √(1 + (clip t ^ 2 + arcHeight t ^ 2) / 6) = _
  rw [arc_radius, arcStrength]
  norm_num

theorem arc_measurable : Measurable fun t => (arc t).q := by
  apply Continuous.measurable
  apply continuous_pi
  intro i
  fin_cases i <;> norm_num [arc, point, variances, arcHeight, clip] <;> fun_prop

theorem rectangle_measurable : Measurable fun x => (rectangle x).q := by
  apply Continuous.measurable
  apply continuous_pi
  intro i
  fin_cases i <;> norm_num [rectangle, point, variances, clip] <;> fun_prop

theorem arc_target (t : ℝ) : (arc t).target = clip t := point_target _ _ _ _

theorem rectangle_target (x : ℝ × ℝ) : (rectangle x).target = clip x.1 :=
  point_target _ _ _ _

theorem rectangle_vertical (x : ℝ × ℝ) : vertical (rectangle x) = clip x.2 :=
  point_vertical _ _ _ _

theorem arc_interior (t : ℝ) (i : GroupIndex) :
    0 < (arc t).q i ∧ (arc t).q i < 2 := variances_interior (clip_le t) (arcHeight_le t) i

theorem rectangle_interior (x : ℝ × ℝ) (i : GroupIndex) :
    0 < (rectangle x).q i ∧ (rectangle x).q i < 2 :=
  variances_interior (clip_le x.1) ((clip_le x.2).trans (by norm_num)) i

/-- A sector is a graph with slope bounded by one even when the radius is zero. -/
theorem sector_slope {x y u v : ℝ} (h : x^2 + u^2 = y^2 + v^2)
    (hx : |x| ≤ u) (hy : |y| ≤ v) : |u - v| ≤ |x - y| := by
  have hu := (abs_nonneg _).trans hx
  have hv := (abs_nonneg _).trans hy
  by_cases hz : 0 < u + v
  · apply le_of_mul_le_mul_right _ hz
    have he : (u - v) * (u + v) = -(x - y) * (x + y) := by linarith
    rw [← abs_of_pos hz, ← abs_mul, he, abs_mul, abs_neg, abs_of_pos hz]
    exact mul_le_mul_of_nonneg_left ((abs_add_le x y).trans (add_le_add hx hy)) (abs_nonneg _)
  have hu' : u = v := by linarith
  rw [hu', sub_self, abs_zero]
  exact abs_nonneg _

theorem arc_slope (x y : ℝ) : |arcHeight x - arcHeight y| ≤ |clip x - clip y| := by
  have h (a : ℝ) : |clip a| ≤ arcHeight a := by
    apply (sq_le_sq₀ (abs_nonneg _) (show 0 ≤ arcHeight a from sqrt_nonneg _)).mp
    rw [sq_abs]
    have he := sq_le_sq.mpr ((clip_le a).trans (le_abs_self _))
    nlinarith [arc_radius a]
  exact sector_slope ((arc_radius x).trans (arc_radius y).symm) (h x) (h y)

theorem arc_lipschitz (x y : ℝ) : gap (arc x) (arc y) ≤ |clip x - clip y| := by
  apply (profile_lipschitz _ _).trans
  refine (sq_le_sq₀ (mag_nonneg _) (abs_nonneg _)).mp ?_
  have he := plane_distance (arc x) (arc y)
  rw [arc_target, arc_target, arc, arc, point_vertical, point_vertical] at he
  have hh := sq_le_sq.mpr (arc_slope x y)
  rw [sq_abs, arc, arc]
  nlinarith [sq_nonneg (clip x - clip y)]

theorem rectangle_lipschitz (x y : ℝ × ℝ) :
    gap (rectangle x) (rectangle y) ≤
      max |clip x.1 - clip y.1| |clip x.2 - clip y.2| := by
  apply (profile_lipschitz _ _).trans
  refine (sq_le_sq₀ (mag_nonneg _) ((abs_nonneg _).trans (le_max_left _ _))).mp ?_
  have he := plane_distance (rectangle x) (rectangle y)
  rw [rectangle_target, rectangle_target, rectangle_vertical, rectangle_vertical] at he
  have hs (t u : ℝ) : t^2 + u^2 ≤ 6 * max |t| |u| ^ 2 := by
    have ht := sq_le_sq.mpr ((le_max_left |t| |u|).trans (le_abs_self _))
    have hu := sq_le_sq.mpr ((le_max_right |t| |u|).trans (le_abs_self _))
    nlinarith [sq_nonneg (max |t| |u|)]
  linarith [hs (clip x.1 - clip y.1) (clip x.2 - clip y.2)]

end GraphClustering.MatrixGeo
end
