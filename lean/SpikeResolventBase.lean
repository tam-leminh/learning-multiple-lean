module

public import ProbeTrace

/-! Positive resolvents outside the squared singular spectrum. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Real InnerProductSpace ContinuousLinearMap
open scoped RealInnerProductSpace
namespace GraphClustering.Spike

open Probe

variable {n p : ℕ} {X : Rect n p} {r t : ℝ} {b c v : E n} {q : E p}

def left (X : Rect n p) (t : ℝ) :=
  Ring.inverse (t • (1 : Op n) - X.comp (adjoint X))

def right (X : Rect n p) (t : ℝ) := left (adjoint X) t

def omitRow (X : Rect n p) (b : E n) := X - rankOne ℝ b (adjoint X b)

theorem omitRow_norm (X : Rect n p) (hb : ‖b‖ = 1) : ‖omitRow X b‖ ≤ ‖X‖ := by
  refine opNorm_le_bound _ (norm_nonneg _) fun z => le_trans ?_ (X.le_opNorm z)
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [omitRow, sub_apply, rankOne_apply, adjoint_inner_left, norm_sub_sq_real,
    norm_smul, real_inner_smul_right, Real.norm_eq_abs, hb, mul_one, sq_abs,
    real_inner_comm (X z)]
  linarith only [sq_nonneg ⟪X z,b⟫]

theorem omitRow_sq (hX : ‖X‖^2 ≤ t-r) (hb : ‖b‖ = 1) :
    ‖omitRow X b‖^2 ≤ t-r :=
  (pow_le_pow_left₀ (norm_nonneg _) (omitRow_norm X hb) 2).trans hX

private theorem coercive (hX : ‖X‖^2 ≤ t-r) (x : E n) :
    r * ‖x‖^2 ≤ ⟪x,(t • (1 : Op n) - X.comp (adjoint X)) x⟫ := by
  rw [sub_apply, smul_apply, one_eval, comp_apply, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, ← adjoint_inner_left, real_inner_self_eq_norm_sq]
  have h := pow_le_pow_left₀ (norm_nonneg _) ((adjoint X).le_opNorm x) 2
  rw [adjoint.norm_map, mul_pow] at h
  linarith only [h, mul_le_mul_of_nonneg_right hX (sq_nonneg ‖x‖)]

theorem resolvent_unit (hr : 0 < r) (hX : ‖X‖^2 ≤ t-r) :
    IsUnit (t • (1 : Op n) - X.comp (adjoint X)) := by
  let T : Op n := t • (1 : Op n) - X.comp (adjoint X)
  have hk : LinearMap.ker T.toLinearMap = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    change T x = 0 at hx
    have h : r * ‖x‖ ^ 2 ≤ ⟪x, T x⟫ := coercive hX x
    rw [hx, inner_zero_right] at h
    by_contra hne
    exact (not_lt.mpr h) (mul_pos hr (pow_pos (norm_pos_iff.mpr hne) 2))
  have hi : LinearMap.range T.toLinearMap = ⊤ := LinearMap.range_eq_top.mpr
    (LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp hk))
  let u := ContinuousLinearEquiv.ofBijective T hk hi
  refine ⟨⟨T,u.symm.toContinuousLinearMap,?_,?_⟩,rfl⟩
  · ext1 x
    exact u.apply_symm_apply x
  · ext1 x
    exact u.symm_apply_apply x

theorem left_apply (hr : 0 < r) (hX : ‖X‖^2 ≤ t-r) (x : E n) :
    t • left X t x - X (adjoint X (left X t x)) = x :=
  congrArg (fun T : Op n => T x) (Ring.mul_inverse_cancel _ (resolvent_unit hr hX))

theorem left_cancel (hr : 0 < r) (hX : ‖X‖^2 ≤ t-r) (x : E n) :
    left X t (t • x - X (adjoint X x)) = x :=
  congrArg (fun T : Op n => T x) (Ring.inverse_mul_cancel _ (resolvent_unit hr hX))

theorem right_apply (hr : 0 < r) (hX : ‖X‖^2 ≤ t-r) (y : E p) :
    t • right X t y - adjoint X (X (right X t y)) = y := by
  have h := left_apply hr (X := adjoint X) (by rwa [adjoint.norm_map]) y (t := t)
  rwa [adjoint_adjoint] at h

theorem right_cancel (hr : 0 < r) (hX : ‖X‖^2 ≤ t-r) (y : E p) :
    right X t (t • y - adjoint X (X y)) = y := by
  have h := left_cancel hr (X := adjoint X) (by rwa [adjoint.norm_map]) y (t := t)
  rwa [adjoint_adjoint] at h

theorem left_bound (hr : 0 < r) (hX : ‖X‖^2 ≤ t-r) (x : E n) :
    r * ‖left X t x‖^2 ≤ ⟪x,left X t x⟫ := by
  have h := coercive hX (left X t x)
  rw [sub_apply, smul_apply, one_eval, comp_apply, left_apply hr hX, real_inner_comm] at h
  exact h

theorem left_norm (hr : 0 < r) (hX : ‖X‖^2 ≤ t-r) : ‖left X t‖ ≤ r⁻¹ := by
  refine opNorm_le_bound _ (by positivity) fun x => ?_
  by_cases hx : left X t x = 0
  · rw [hx, norm_zero]
    positivity
  rw [le_inv_mul_iff₀ hr]
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hx)
  rw [mul_assoc, ← sq]
  exact (left_bound hr hX x).trans ((le_abs_self _).trans (abs_real_inner_le_norm _ _))

theorem right_norm (hr : 0 < r) (hX : ‖X‖^2 ≤ t-r) : ‖right X t‖ ≤ r⁻¹ :=
  left_norm hr (by rwa [adjoint.norm_map] : ‖adjoint X‖^2 ≤ t-r)

theorem left_pos (hr : 0 < r) (hX : ‖X‖^2 ≤ t-r) (hb : ‖b‖ = 1) :
    0 < ⟪b,left X t b⟫ := by
  have hne : left X t b ≠ 0 := by
    intro hz
    have h := left_apply hr hX b
    rw [hz, smul_zero, map_zero, map_zero, sub_zero] at h
    rw [← h, norm_zero] at hb
    exact zero_ne_one hb
  exact (mul_pos hr (pow_pos (norm_pos_iff.mpr hne) 2)).trans_le (left_bound hr hX b)

theorem left_sym (hr : 0 < r) (hX : ‖X‖^2 ≤ t-r) : Sym (left X t) := by
  intro x y
  have hy := congrArg (fun z => ⟪left X t x,z⟫) (left_apply hr hX y)
  have hx := congrArg (fun z => ⟪z,left X t y⟫) (left_apply hr hX x)
  rw [inner_sub_right, real_inner_smul_right, ← adjoint_inner_left X] at hy
  rw [inner_sub_left, real_inner_smul_left, ← adjoint_inner_right X] at hx
  exact hy.symm.trans hx

theorem right_sym (hr : 0 < r) (hX : ‖X‖^2 ≤ t-r) : Sym (right X t) :=
  left_sym hr (by rwa [adjoint.norm_map] : ‖adjoint X‖^2 ≤ t-r)

theorem adjoint_left (hr : 0 < r) (hX : ‖X‖^2 ≤ t-r) (x : E n) :
    adjoint X (left X t x) = right X t (adjoint X x) := by
  have hh := congrArg (adjoint X) (left_apply hr hX x)
  rw [map_sub,map_smul] at hh
  exact (right_cancel hr hX (adjoint X (left X t x))).symm.trans (congrArg (right X t) hh)

end GraphClustering.Spike
end
