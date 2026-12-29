module

public import ProbeClip

/-! Scalar and operator bounds for the clipped matrix. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real InnerProductSpace ContinuousLinearMap
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Probe

variable {n p i : ℕ}


theorem clip_ratio {y : ℝ} (hy : 0 ≤ y) :
    y ≤ 1+y^4 ∧ 1 - (1+y^4)⁻¹ ≤ y^2 ∧ 1 - (1+y^4)⁻¹ ≤ y^3 := by
  have h : y ≤ 1+y^4 := by nlinarith [sq_nonneg (y^2-1/2),sq_nonneg (y-1/2)]
  refine ⟨h,?_,?_⟩
  · field_simp
    nlinarith [mul_nonneg (sq_nonneg y) (sq_nonneg (y^2-1/2))]
  · field_simp
    nlinarith [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ y^3)]

theorem eig_bounds {s : ℝ} (hs : 0 < s) (x : ℝ) :
    |eig s x| ≤ s⁻¹ ∧ |eig s x| ≤ |x| ∧ x^2 - (eig s x)^2 ≤ 2*s^2*x^4 ∧
      |x - eig s x| ≤ s^3*x^4 := by
  obtain ⟨h₁,h₂,h₃⟩ := clip_ratio (abs_nonneg (s*x))
  have he : |s*x|^4 = (s*x)^4 := by rw [show (4:ℕ) = 2*2 from rfl,pow_mul,sq_abs,pow_mul]
  rw [he,abs_mul,abs_of_pos hs] at h₁ h₂ h₃
  let u := (1+(s*x)^4)⁻¹
  have hu : 0 ≤ u := by unfold u; positivity
  have hl : u ≤ 1 := inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))
  have e : eig s x = x * u := div_eq_mul_inv _ _
  rw [e,abs_mul,abs_of_nonneg hu]
  refine ⟨?_,mul_le_of_le_one_right (abs_nonneg _) hl,?_,?_⟩
  · unfold u
    field_simp
    linarith
  · rw [mul_pow s |x|,sq_abs] at h₂
    calc
      _ = x^2 * ((1-u)*(1+u)) := by ring
      _ ≤ x^2 * ((s^2*x^2)*2) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        exact mul_le_mul h₂ (by linarith) (by linarith) (by positivity)
      _ = _ := by ring
  · rw [← mul_one_sub,abs_mul,abs_of_nonneg (sub_nonneg.mpr hl)]
    refine (mul_le_mul_of_nonneg_left h₃ (abs_nonneg _)).trans_eq ?_
    rw [mul_pow,← mul_left_comm,← pow_succ',show (3:ℕ)+1 = 2*2 from rfl,pow_mul,sq_abs]
    ring

structure ClipBounds (H K : Op n) (s : ℝ) : Prop where
  symm : Sym K
  op : ‖K‖ ≤ s⁻¹
  second : tr (K^2) ≤ tr (H^2)
  fourth : tr (K^4) ≤ tr (H^4)
  loss : tr (H^2) - tr (K^2) ≤ 2*s^2*tr (H^4)
  act : ∀ x, ‖K x‖^2 ≤ ‖x‖^2 + ‖(H^2) x‖^2
  act₂ : ∀ x, ‖(K^2) x‖ ≤ ‖(H^2) x‖
  form : ∀ x, |⟪x,H x⟫ - ⟪x,K x⟫| ≤ s^3 * ‖(H^2) x‖^2

theorem clip_bounds {H : Op n} (hH : Sym H) {r D : ℝ} (hr : 0 < r) (hd : 0 < D) :
    ClipBounds H (clip r D H) (√r/D) := by
  let s := √r/D
  have hs : 0 < s := by unfold s; positivity
  obtain ⟨b,v,hb⟩ := diagonalize hH
  have hk := hb.clip_spec hr.le D
  have h (k) := eig_bounds hs (v k)
  have hp (k) (d : ℕ) : (eig s (v k))^(2*d) ≤ (v k)^(2*d) := by
    rw [pow_mul,pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg _) (sq_le_sq.mpr (h k).2.1) _
  refine ⟨hk.sym,hk.opBound (inv_nonneg.mpr hs.le) (fun k => (h k).1),?_,?_,?_,?_,?_,?_⟩
  · rw [(hb.pow 2).trace,(hk.pow 2).trace]
    exact sum_le_sum fun k _ => hp k 1
  · rw [(hb.pow 4).trace,(hk.pow 4).trace]
    exact sum_le_sum fun k _ => hp k 2
  · rw [(hb.pow 2).trace,(hk.pow 2).trace,(hb.pow 4).trace,← sum_sub_distrib,mul_sum]
    exact sum_le_sum fun k _ => (h k).2.2.1
  · intro x
    rw [hk.norm_sq,(hb.pow 2).norm_sq,← basis_energy b x,← sum_add_distrib]
    refine sum_le_sum fun k _ => ?_
    have he := hp k 1
    have hv : (eig s (v k))^2 ≤ 1 + ((v k)^2)^2 := by
      nlinarith [show (eig s (v k))^2 ≤ (v k)^2 from he,sq_nonneg (v k^2-1/2)]
    simpa only [add_mul,one_mul] using mul_le_mul_of_nonneg_right hv (sq_nonneg ⟪b k,x⟫)
  · intro x
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [(hk.pow 2).norm_sq,(hb.pow 2).norm_sq]
    exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (sq_nonneg _) (show (eig s (v k))^2 ≤ (v k)^2 from hp k 1) 2) (sq_nonneg _)
  · intro x
    rw [hb.form,hk.form,(hb.pow 2).norm_sq,← sum_sub_distrib,mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
    rw [← sub_mul,abs_mul,abs_of_nonneg (sq_nonneg ⟪b k,x⟫),← mul_assoc,← pow_mul (v k)]
    exact mul_le_mul_of_nonneg_right (h k).2.2.2 (sq_nonneg _)

end GraphClustering.Probe
end
