module

public import RowStatsBase

/-! Stability of the ratio after clipping each denominator to a common compact interval. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.Inference GraphClustering.PairTest GraphClustering.Replicate GraphClustering.Cycle GraphClustering.LoadingPath
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.RowStats

variable {ℓ n p m : ℕ} {P : Population ℓ} {F : Classes ℓ}
variable {δ R b l u v a c M K t : ℝ} {η : Param ℓ} {g : Cube.Given}
variable {x y z A D θ : ℝ}


def restrict (a M x : ℝ) := max a (min M x)

def report (a M x y z : ℝ) := z / (restrict a M x * restrict a M y) - 1

def constant (a M : ℝ) := 3 * ((1 + 2*M) / a^2)^2

theorem moves (hx : x ∈ Set.Icc a M) (y : ℝ) :
    |restrict a M y - x| ≤ |y - x| := by
  rw [restrict]
  obtain ⟨hl,hu⟩ := hx
  rcases le_total M y with h|h
  · rw [min_eq_left h,max_eq_right (hl.trans hu),abs_of_nonneg (sub_nonneg.mpr hu),
      abs_of_nonneg (sub_nonneg.mpr (hu.trans h))]
    linarith
  rw [min_eq_right h]
  rcases le_total a y with hy|hy
  · rw [max_eq_right hy]
  rw [max_eq_left hy,abs_of_nonpos (sub_nonpos.mpr hl),abs_of_nonpos (sub_nonpos.mpr (hy.trans hl))]
  linarith

theorem product_error (ha : 0 < a) (hA : A ∈ Set.Icc a M) (hD : D ∈ Set.Icc a M)
    (x y : ℝ) :
    |A*D - restrict a M x * restrict a M y| ≤ M * (|x-A|+|y-D|) := by
  have hu : restrict a M x ∈ Set.Icc a M :=
    ⟨le_max_left _ _,max_le (hA.1.trans hA.2) (min_le_left _ _)⟩
  rw [show A*D - restrict a M x * restrict a M y =
    D * (A-restrict a M x) + restrict a M x * (D-restrict a M y) by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos (ha.trans_le hD.1),abs_of_pos (ha.trans_le hu.1),
    abs_sub_comm A,abs_sub_comm D,mul_add]
  have hM := (ha.trans_le hA.1).trans_le hA.2
  exact add_le_add (mul_le_mul hD.2 (moves hA x) (abs_nonneg _) hM.le)
    (mul_le_mul hu.2 (moves hD y) (abs_nonneg _) hM.le)

theorem abs_error (ha : 0 < a) (hA : A ∈ Set.Icc a M) (hD : D ∈ Set.Icc a M)
    (hθ : |θ| ≤ 1) (x y z : ℝ) :
    |report a M x y z - θ| ≤
      (1 + 2*M)/a^2 * (|x-A| + |y-D| + |z-A*(D*(1+θ))|) := by
  let U := restrict a M x * restrict a M y
  have hu : a^2 ≤ U := by
    rw [sq]
    exact mul_le_mul (le_max_left _ _) (le_max_left _ _) ha.le (ha.le.trans (le_max_left _ _))
  have hp := (sq_pos_of_pos ha).trans_le hu
  have hh : |1+θ| ≤ 2 := by linarith [abs_add_le 1 θ,abs_one (α := ℝ)]
  have hM := (ha.trans_le hA.1).trans_le hA.2
  let E := |x-A|+|y-D|
  let W := z-A*(D*(1+θ))
  have hcost : |W + (A*D-U)*(1+θ)| ≤ (1+2*M)*(E+|W|) := by
    refine (abs_add_le ..).trans ?_
    rw [abs_mul]
    have ht := mul_le_mul (product_error ha hA hD x y) hh (abs_nonneg _)
      (by positivity : 0 ≤ M*(|x-A|+|y-D|))
    have he : 0 ≤ E := by unfold E; positivity
    exact (add_le_add_right ht |W|).trans (by unfold E at *; nlinarith [mul_nonneg hM.le (abs_nonneg W)])
  have he : report a M x y z - θ = (W + (A*D-U)*(1+θ))/U := by
    change z/U-1-θ = _
    unfold W
    field_simp
    ring
  rw [he,abs_div,abs_of_pos hp,div_mul_eq_mul_div]
  exact div_le_div₀ (by positivity) hcost (sq_pos_of_pos ha) hu

theorem triple_sq (x y z : ℝ) : (|x| + |y| + |z|)^2 ≤ 3 * (x^2 + y^2 + z^2) := by
  nlinarith [sq_nonneg (|x|-|y|),sq_nonneg (|x|-|z|),sq_nonneg (|y|-|z|),
    sq_abs x,sq_abs y,sq_abs z]

theorem report_error (ha : 0 < a) (hA : A ∈ Set.Icc a M) (hD : D ∈ Set.Icc a M)
    (hθ : |θ| ≤ 1) (x y z : ℝ) :
    (report a M x y z - θ)^2 ≤
      constant a M * ((x-A)^2 + (y-D)^2 + (z-A*(D*(1+θ)))^2) := by
  rw [← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) (abs_error ha hA hD hθ x y z) 2).trans ?_
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left (triple_sq _ _ _) (sq_nonneg _)).trans_eq (by unfold constant;ring)

end GraphClustering.RowStats
end
