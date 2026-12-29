module

public import ProbeMGF

/-! The exact rational clipping operator and its eigenvalues. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real InnerProductSpace ContinuousLinearMap
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Probe

variable {n p i : ℕ}


theorem pos_unit (T : Op n) (h : ∀ x, ‖x‖^2 ≤ ⟪x,T x⟫) : IsUnit T := by
  have hk : LinearMap.ker T.toLinearMap = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    change T x = 0 at hx
    have h' := h x
    rw [hx,inner_zero_right] at h'
    exact norm_eq_zero.mp (le_antisymm (by nlinarith) (norm_nonneg _))
  have hr : LinearMap.range T.toLinearMap = ⊤ := LinearMap.range_eq_top.mpr
    (LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp hk))
  let u := ContinuousLinearEquiv.ofBijective T hk hr
  refine ⟨⟨T,u.symm.toContinuousLinearMap,?_,?_⟩,rfl⟩
  · ext1 x
    exact u.apply_symm_apply x
  · ext1 x
    exact u.symm_apply_apply x

theorem minverse : Measurable (Ring.inverse (M₀ := Op n)) := by
  let S := {x : Op n | IsUnit x}
  have hm : MeasurableSet S := Units.isOpen.measurableSet
  have h : ContinuousOn Ring.inverse S := by
    rintro _ ⟨u,rfl⟩
    exact (NormedRing.inverse_continuousAt u).continuousWithinAt
  have he : Ring.inverse = S.piecewise Ring.inverse (fun _ => (0 : Op n)) := by
    funext T
    by_cases hT : T ∈ S
    · rw [Set.piecewise_eq_of_mem _ _ _ hT]
    · rw [Set.piecewise_eq_of_notMem _ _ _ hT,Ring.inverse_non_unit _ hT]
  rw [he]
  exact h.measurable_piecewise continuousOn_const hm

def clip (r D : ℝ) (H : Op n) : Op n := H * Ring.inverse (1 + (r^2 / D^4) • H^4)
def eig (s x : ℝ) : ℝ := x / (1 + (s*x)^4)

theorem mclip (r D : ℝ) : Measurable (clip (n := n) r D) := by
  have h : Continuous (fun H : Op n => 1 + (r^2 / D^4) • H^4) := by fun_prop
  exact measurable_id.mul (minverse.comp h.measurable)

theorem one_eval (x : E n) : (1 : Op n) x = x := rfl

theorem fourth_sq (H : Op n) : H^4 = (H^2)^2 := (pow_mul H 2 2)

theorem clip_unit {H : Op n} (h : Sym H) (r D : ℝ) :
    IsUnit (1 + (r^2 / D^4) • H^4) := by
  apply pos_unit
  intro x
  rw [fourth_sq,add_apply,one_eval,smul_apply,inner_add_right,
    real_inner_self_eq_norm_sq,real_inner_smul_right,square_eval,
    ← sym_inner (sym_square h),real_inner_self_eq_norm_sq]
  exact le_add_of_nonneg_right (by positivity)

theorem Diagonal.clip_spec {H : Op n} {b : OrthonormalBasis (Fin n) ℝ (E n)}
    {v : Fin n → ℝ} (h : Diagonal H b v) {r : ℝ} (hr : 0 ≤ r) (D : ℝ) :
    Diagonal (clip r D H) b (fun k => eig (√r/D) (v k)) := by
  intro k
  let T := 1 + (r^2 / D^4) • H^4
  let y := 1 + (√r/D*v k)^4
  have hy : y ≠ 0 := by unfold y; positivity
  have he : T (b k) = y • b k := by
    unfold T y
    rw [add_apply,one_eval,smul_apply,h.pow 4,smul_smul,mul_pow,div_pow,
      show (√r)^4 = r^2 by rw [show (4:ℕ) = 2*2 from rfl,pow_mul,Real.sq_sqrt hr],
      add_smul,one_smul]
  have hi : Ring.inverse T (b k) = y⁻¹ • b k := by
    have h' := congrArg (fun M : Op n => M (b k)) (Ring.inverse_mul_cancel T (clip_unit h.sym r D))
    change Ring.inverse T (T (b k)) = b k at h'
    rw [he,map_smul] at h'
    exact (inv_smul_smul₀ hy _).symm.trans (congrArg (y⁻¹ • ·) h')
  change H (Ring.inverse T (b k)) = (v k / y) • b k
  rw [hi,map_smul,h,smul_smul,div_eq_mul_inv,mul_comm]

end GraphClustering.Probe
end
