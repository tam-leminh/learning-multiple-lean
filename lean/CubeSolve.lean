module

public import CubeVariables

/-! Solving the endpoint equation on the branch through independence. -/

@[expose] public section
noncomputable section
open Finset MeasureTheory Filter Real GraphClustering.Degree GraphClustering.LocalLaw
open scoped Topology ContDiff Classical
namespace GraphClustering.Cube

/-- Rationalizing avoids division by the quadratic coefficient. -/
def root (a b c : ℝ) := (2*c) / (√(b^2 - 4*a*c) - b)

theorem root_eq {a b c : ℝ} (hb : b < 0) (hd : 0 < b^2 - 4*a*c) :
    a * root a b c ^ 2 + b * root a b c + c = 0 := by
  have hs := Real.sq_sqrt hd.le
  have hu : 0 < √(b^2 - 4*a*c) - b :=
    sub_pos.mpr (hb.trans_le (Real.sqrt_nonneg _))
  unfold root
  set v := √(b^2 - 4*a*c)
  field_simp [hu.ne']
  linear_combination c * hs

theorem smooth_root {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
    {a b c : E → ℝ} (ha : ContDiffAt ℝ ∞ a x) (hb : ContDiffAt ℝ ∞ b x)
    (hc : ContDiffAt ℝ ∞ c x) (h₁ : b x < 0) (h₂ : 0 < b x^2 - 4*a x*c x) :
    ContDiffAt ℝ ∞ (fun y => root (a y) (b y) (c y)) x :=
  ContDiffAt.div (contDiffAt_const.mul hc)
    ((((hb.pow 2).sub ((contDiffAt_const.mul ha).mul hc)).sqrt h₂.ne').sub hb)
    (sub_pos.mpr (h₁.trans_le (Real.sqrt_nonneg _))).ne'

variable {ℓ : ℕ} {i j : Fin ℓ} {g : Given}

def interaction (P : Population ℓ) (x : Point i j g) := P.τ + delta x 0
def level (P : Population ℓ) (x : Point i j g) := strength P (star P) + delta x 1
def target (P : Population ℓ) (x : Point i j g) :=
  ((level P x ^ 2)⁻¹ - vertex P (q P x) (q P x)) / factor P (interaction P x)
def quad (P : Population ℓ) (i j : Fin ℓ) := edge P (axis P i j) (axis P i j)
def slope (P : Population ℓ) (x : Point i j g) := 2 * edge P (base P x true) (axis P i j)
def gap (P : Population ℓ) (x : Point i j g) :=
  edge P (base P x true) (base P x true) - √(target P x)
def adjustment (P : Population ℓ) (x : Point i j g) :=
  root (quad P i j) (slope P x) (gap P x)
def triple (P : Population ℓ) (x : Point i j g) : Triple ℓ :=
  (q P x, r P x (adjustment P x), interaction P x)

theorem interaction_zero (P : Population ℓ) :
    interaction P (0 : Point i j g) = P.τ := by simp [interaction,delta]

theorem level_zero (P : Population ℓ) :
    level P (0 : Point i j g) = strength P (star P) := by simp [level,delta]

variable [NeZero ℓ] (P : Population ℓ)

theorem target_zero (ht : P.τ ≠ 0) (hb : P.B < 1) :
    target P (0 : Point i j g) = (rStar^2)^2 := by
  rw [target,level_zero,interaction_zero,q_zero,vertex_one,strength,inv_pow,
    Real.sq_sqrt (star_pos P ht hb).le,inv_inv,star_value,add_sub_cancel_left,
    mul_div_cancel_left₀ _ (factor_pos P ht hb).ne']

theorem gap_zero (ht : P.τ ≠ 0) (hb : P.B < 1) :
    gap P (0 : Point i j g) = 0 := by
  simp only [gap, base_zero, ite_true, edge_const, tilted_const, target_zero P ht hb,
    Real.sqrt_sq (sq_nonneg rStar)]
  ring

theorem slope_neg (hij : i < j) : slope P (0 : Point i j g) < 0 := by
  simp only [slope,base_zero,ite_true,edge_const,tilted_axis]
  have hr : 0 < rStar := by linarith [rStar_bounds.1]
  exact mul_neg_of_pos_of_neg (by norm_num)
    (mul_neg_of_pos_of_neg hr (sub_neg.mpr (P.ordered hij)))

theorem triple_zero (ht : P.τ ≠ 0) (hb : P.B < 1) :
    triple P (0 : Point i j g) = star P := by
  simp [triple, q_zero, interaction_zero, r, adjustment, root, gap_zero P ht hb, base_zero, star]

omit [NeZero ℓ] in
theorem calibration {x : Point i j g}
    (hl : 0 < level P x) (hf : 0 < factor P (interaction P x))
    (ht : 0 < target P x) (hs : slope P x < 0)
    (hd : 0 < slope P x ^ 2 - 4 * quad P i j * gap P x) :
    strength P (triple P x) = level P x ∧
    level P x ^ 2 * phiVal P (triple P x) = 1 := by
  have hr := root_eq hs hd
  have he : edge P (triple P x).2.1 (triple P x).2.1 = √(target P x) := by
    change edge P (r P x (adjustment P x)) (r P x (adjustment P x)) = _
    rw [r, edge, gram_quad, gram_symm _ _ (axis P i j) (base P x true)]
    change quad P i j * adjustment P x ^ 2 + slope P x * adjustment P x + gap P x = 0 at hr
    unfold quad slope gap edge at hr
    linarith only [hr]
  have hφ : phiVal P (triple P x) = (level P x ^ 2)⁻¹ := by
    rw [phiVal,he,Real.sq_sqrt ht.le]
    change vertex P (q P x) (q P x) + factor P (interaction P x) * target P x = _
    rw [target, mul_div_cancel₀ _ hf.ne', add_sub_cancel]
  rw [strength,hφ,Real.sqrt_inv, Real.sqrt_sq hl.le, inv_inv,
    mul_inv_cancel₀ (pow_ne_zero _ hl.ne')]
  exact ⟨rfl,rfl⟩

end GraphClustering.Cube
end
