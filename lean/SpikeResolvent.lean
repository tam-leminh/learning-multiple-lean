module

public import SpikeResolventBase

/-! The rectangular trace identity, row deletion, and the deterministic
right-singular-vector estimate for a rank-one perturbation. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Real InnerProductSpace ContinuousLinearMap
open scoped RealInnerProductSpace
namespace GraphClustering.Spike

open Probe

variable {n p : ℕ} {X : Rect n p} {r t : ℝ} {b c v : E n} {q : E p}

theorem trace_eq (hr : 0 < r) (hX : ‖X‖^2 ≤ t-r) :
    t * tr (left X t) = t * tr (right X t) + n - p := by
  let U := (right X t).comp (adjoint X)
  have hl : t • left X t - 1 = X.comp U := by
    ext1 x
    rw [sub_apply, smul_apply, one_eval]
    have h := left_apply hr hX x
    rw [adjoint_left hr hX] at h
    exact sub_eq_iff_eq_add'.mpr (sub_eq_iff_eq_add.mp h)
  have hh : t • right X t - 1 = U.comp X := by
    ext1 y
    rw [sub_apply, smul_apply, one_eval]
    have h := right_cancel hr hX y
    rw [map_sub, map_smul] at h
    exact sub_eq_iff_eq_add'.mpr (sub_eq_iff_eq_add.mp h)
  have he : tr (X.comp U) = tr (U.comp X) :=
    LinearMap.trace_comp_comm' U.toLinearMap X.toLinearMap
  rw [← hl, ← hh, map_sub, map_sub, map_smul, map_smul, tr_one, tr_one,
    Fintype.card_fin, Fintype.card_fin, smul_eq_mul, smul_eq_mul] at he
  linarith only [he]

private theorem omitRow_gram (X : Rect n p) (hb : ‖b‖ = 1) (z : E p) :
    adjoint (omitRow X b) (omitRow X b z) =
      adjoint X (X z) - ⟪adjoint X b,z⟫ • adjoint X b := by
  have ho : ⟪b,omitRow X b z⟫ = 0 := by
    rw [omitRow, sub_apply, rankOne_apply, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hb, adjoint_inner_left, one_pow, mul_one, sub_self]
  have ha : adjoint (omitRow X b) = adjoint X - rankOne ℝ (adjoint X b) b := by
    rw [omitRow, map_sub, adjoint_rankOne]
  rw [ha, sub_apply, rankOne_apply, ho, zero_smul, sub_zero, omitRow, sub_apply,
    rankOne_apply, map_sub, map_smul]

private theorem right_row (hr : 0 < r) (hX : ‖X‖^2 ≤ t-r) (hb : ‖b‖ = 1) (y : E p) :
    right X t y = right (omitRow X b) t y +
      ⟪adjoint X b,right X t y⟫ • right (omitRow X b) t (adjoint X b) := by
  have h := right_cancel hr (omitRow_sq hX hb) (right X t y)
  have hsub (u v w : E p) : u - (v-w) = u - v + w := by abel
  rw [omitRow_gram X hb, hsub, right_apply hr hX, map_add, map_smul] at h
  exact h.symm

theorem trace_omitRow (hr : 0 < r) (hX : ‖X‖^2 ≤ t-r) (hb : ‖b‖ = 1) :
    |tr (right X t) - tr (right (omitRow X b) t)| ≤ r⁻¹ ^ 2 * ‖X‖^2 := by
  let d := adjoint X b
  have he : right X t - right (omitRow X b) t =
      rankOne ℝ (right (omitRow X b) t d) (right X t d) := by
    ext1 y
    rw [sub_apply, rankOne_apply, sym_inner (right_sym hr hX)]
    exact sub_eq_iff_eq_add'.mpr (right_row hr hX hb y)
  have hd : ‖d‖ ≤ ‖X‖ := by
    simpa only [adjoint.norm_map,hb,mul_one] using (adjoint X).le_opNorm b
  have ha : ‖right X t d‖ ≤ r⁻¹ * ‖X‖ := ((right X t).le_opNorm d).trans
    (mul_le_mul (right_norm hr hX) hd (norm_nonneg _) (by positivity))
  have hc : ‖right (omitRow X b) t d‖ ≤ r⁻¹ * ‖X‖ :=
    ((right (omitRow X b) t).le_opNorm d).trans
      (mul_le_mul (right_norm hr (omitRow_sq hX hb)) hd (norm_nonneg _) (by positivity))
  rw [← map_sub, he, tr_rank, ← mul_pow, sq]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul ha hc (norm_nonneg _) (by positivity))

private theorem left_pair (hr : 0 < r) (hX : ‖X‖^2 ≤ t-r) (b c : E n) :
    t * ⟪b,left X t c⟫ = ⟪b,c⟫ + ⟪adjoint X b,right X t (adjoint X c)⟫ := by
  have h := congrArg (fun z => ⟪b,z⟫) (left_apply hr hX c)
  rw [inner_sub_right, real_inner_smul_right, ← adjoint_inner_left X, adjoint_left hr hX] at h
  exact sub_eq_iff_eq_add.mp h

private theorem right_diag (hr : 0 < r) (hX : ‖X‖^2 ≤ t-r) (hb : ‖b‖ = 1) :
    right X t (adjoint X b) =
      (t * ⟪b,left X t b⟫) • right (omitRow X b) t (adjoint X b) := by
  have h := left_pair hr hX b b
  rw [real_inner_self_eq_norm_sq,hb,one_pow] at h
  rw [h, add_smul, one_smul]
  exact right_row hr hX hb _

theorem left_diag (hr : 0 < r) (hX : ‖X‖^2 ≤ t-r) (hb : ‖b‖ = 1) :
    t * ⟪b,left X t b⟫ * (1 - ⟪adjoint X b,right (omitRow X b) t (adjoint X b)⟫) = 1 := by
  have h := left_pair hr hX b b
  rw [real_inner_self_eq_norm_sq,hb,one_pow,right_diag hr hX hb,real_inner_smul_right] at h
  linarith only [h]

theorem left_offdiag (hr : 0 < r) (hX : ‖X‖^2 ≤ t-r) (hb : ‖b‖ = 1) (hbc : ⟪b,c⟫ = 0) :
    ⟪b,left X t c⟫ =
      ⟪b,left X t b⟫ * ⟪adjoint X b,right (omitRow X b) t (adjoint X c)⟫ := by
  have h := left_pair hr hX b c
  rw [hbc,zero_add,← sym_inner (right_sym hr hX),right_diag hr hX hb,
    real_inner_smul_left,sym_inner (right_sym hr (omitRow_sq hX hb))] at h
  have ht : 0 < t := by linarith only [hX, hr, sq_nonneg ‖X‖]
  apply mul_left_cancel₀ ht.ne'
  rw [mul_assoc] at h
  exact h

theorem outlier (hr : 0 < r) (hX : ‖X‖^2 ≤ t-r)
    (hq : ‖q‖ = 1) (hXq : X q = 0) (hv : 1 < ⟪v,left X t v⟫) :
    t < ‖X + rankOne ℝ v q‖^2 := by
  let y := left X t v
  let A := X + rankOne ℝ v q
  have he : t * ‖y‖^2 - ‖adjoint X y‖^2 = ⟪v,y⟫ := by
    have h := congrArg (fun z => ⟪z,y⟫) (left_apply hr hX v)
    change ⟪t • y - X (adjoint X y),y⟫ = ⟪v,y⟫ at h
    rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
      ← adjoint_inner_right X,real_inner_self_eq_norm_sq] at h
    exact h
  have hs : ‖adjoint A y‖^2 = ‖adjoint X y‖^2 + ⟪v,y⟫^2 := by
    unfold A
    rw [map_add, adjoint_rankOne, add_apply, rankOne_apply,
      norm_add_sq_real, norm_smul, Real.norm_eq_abs, hq, mul_one, sq_abs,
      real_inner_smul_right, adjoint_inner_left, hXq, inner_zero_right]
    ring
  have h := pow_le_pow_left₀ (norm_nonneg _) ((adjoint A).le_opNorm y) 2
  rw [hs,adjoint.norm_map,mul_pow] at h
  by_contra! hu
  have hp := mul_le_mul_of_nonneg_right (show ‖A‖^2 ≤ t from hu) (sq_nonneg ‖y‖)
  have hh : 0 < ⟪v,y⟫ * (⟪v,y⟫ - 1) := mul_pos (zero_lt_one.trans hv) (sub_pos.mpr hv)
  linarith only [hh,hp,h,he]

/-- A unit right vector within half the separation in squared norm has
nontrivial overlap. This also covers any maximizing singular vector. -/
theorem near_maximizer {L : ℝ} {u : E p} (hr : 0 < r) (hL : 1 ≤ L)
    (hX : ‖X‖^2 ≤ t-r) (ht : t ≤ L^2) (hv : ‖v‖ ≤ L) (hu : ‖u‖ = 1)
    (hmax : t-r/2 ≤ ‖(X + rankOne ℝ v q) u‖^2) :
    r/(6*L^2) ≤ |⟪u,q⟫| := by
  have hLp : 0 < L := zero_lt_one.trans_le hL
  let a := |⟪u,q⟫|
  have ha : 0 ≤ a := abs_nonneg _
  have hA : ‖(X + rankOne ℝ v q) u‖ ≤ ‖X‖ + a * L := by
    rw [add_apply, rankOne_apply]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · simpa only [hu, mul_one] using X.le_opNorm u
    · rw [norm_smul, Real.norm_eq_abs, real_inner_comm u q]
      exact mul_le_mul_of_nonneg_left hv ha
  have hx : ‖X‖ ≤ L := le_of_sq_le_sq (by linarith only [hX,ht,hr]) hLp.le
  change r / (6*L^2) ≤ a
  rw [div_le_iff₀ (by positivity)]
  by_cases hh : a ≤ 1
  · have h₁ := mul_le_mul_of_nonneg_right hx (mul_nonneg ha hLp.le)
    have h₂ := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right ha hh) (sq_nonneg L)
    have h₃ := hmax.trans (pow_le_pow_left₀ (norm_nonneg _) hA 2)
    linarith only [hX,h₁,h₂,h₃]
  · have hm := mul_le_mul_of_nonneg_right (le_of_not_ge hh) (sq_nonneg L)
    linarith only [hm,hr,hX,ht,sq_nonneg ‖X‖]

end GraphClustering.Spike
end
