module

public import ProbeTilt
public import ProbeDiagonal

/-! Gaussian quadratic and linear exponential moments in Appendix S. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real InnerProductSpace ContinuousLinearMap
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Probe

variable {n p i : ℕ}


theorem quadratic_mgf {T : Op n} (hT : Sym T) (l : E n) {t : ℝ}
    (ht : |t| * ‖T‖ ≤ 1/4) :
    (∫⁻ z, ex (t * (⟪z,T z⟫ - tr T + ⟪l,z⟫)) ∂stdGaussian (E n)) ≤
      ex (t^2 * (4 * tr (T^2) + ‖l‖^2)) := by
  obtain ⟨b,v,hb⟩ := diagonalize hT
  let a := fun k => t * v k
  let c := fun k => t * ⟪b k,l⟫
  have ha (k) : a k ≤ 1/4 := by
    refine (le_abs_self _).trans ?_
    rw [show a k = t * v k from rfl,abs_mul]
    exact (mul_le_mul_of_nonneg_left (hb.bound _) (abs_nonneg _)).trans ht
  have hm : Measurable (fun z => ex (t * (⟪z,T z⟫ - tr T + ⟪l,z⟫))) := by
    unfold ex
    fun_prop
  rw [stdGaussian_eq_map_pi_orthonormalBasis b,lintegral_map hm (by fun_prop)]
  refine le_trans (le_of_eq ?_) ((tilt_sum a c ha).trans_eq ?_)
  · apply lintegral_congr
    intro x
    rw [hb.sum,basis_pair,hb.trace,inner_sum,← sum_sub_distrib,← sum_add_distrib,mul_sum]
    refine congrArg ex (sum_congr rfl fun k _ => ?_)
    rw [real_inner_smul_right,real_inner_comm (b k) l]
    unfold a c
    ring
  · rw [(hb.pow 2).trace, ← basis_energy b l,mul_sum,← sum_add_distrib,mul_sum]
    refine congrArg ex (sum_congr rfl fun k _ => ?_)
    unfold a c
    ring

/-- The normalized form in (96). -/
theorem normalized_mgf {T : Op n} (hT : Sym T) (l : E n) (hn : 0 < n) {t : ℝ}
    (ht : |t| * ‖T‖ ≤ n/4) :
    (∫⁻ z, ex (t * (⟪(√n)⁻¹ • z,T ((√n)⁻¹ • z)⟫ - tr T / n + ⟪l,(√n)⁻¹ • z⟫))
      ∂stdGaussian (E n)) ≤ ex (t^2 * (4 * tr (T^2) / (n:ℝ)^2 + ‖l‖^2 / n)) := by
  have hd : (0:ℝ) < n := by exact_mod_cast hn
  have hc : |t / n| * ‖T‖ ≤ 1/4 := by
    rw [abs_div,abs_of_pos hd,div_mul_eq_mul_div,div_le_iff₀ hd]
    linarith
  refine le_trans (le_of_eq ?_) ((quadratic_mgf hT (√n • l) hc).trans_eq ?_)
  · apply lintegral_congr
    intro z
    rw [map_smul,real_inner_smul_left,real_inner_smul_right,real_inner_smul_right,
      real_inner_smul_left]
    congr 1
    have hs := Real.sqrt_pos.mpr hd
    field_simp
    rw [Real.sq_sqrt hd.le]
    ring
  · rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,Real.sq_sqrt hd.le]
    congr 1
    field_simp

theorem mul_eval (S T : Op n) (x : E n) : (S*T) x = S (T x) := rfl
theorem square_eval (T : Op n) (x : E n) : (T^2) x = T (T x) := by rw [sq,mul_eval]
theorem sym_inner {T : Op n} (hT : Sym T) (x y : E n) : ⟪T x,y⟫ = ⟪x,T y⟫ := hT x y
theorem sym_adjoint {T : Op n} (hT : Sym T) : adjoint T = T := by
  ext1 x
  exact ext_inner_right ℝ fun y => (adjoint_inner_left T y x).trans (sym_inner hT x y).symm

theorem sym_square {T : Op n} (hT : Sym T) : Sym (T^2) := by
  intro x y
  change ⟪(T^2) x,y⟫ = ⟪x,(T^2) y⟫
  rw [square_eval,square_eval,sym_inner hT (T x),sym_inner hT]

theorem gram_sym (U : Op n) : Sym (adjoint U * U) := by
  intro x y
  change ⟪adjoint U (U x),y⟫ = ⟪x,adjoint U (U y)⟫
  rw [adjoint_inner_left,adjoint_inner_right]

theorem gram_tr_bound (U : Op n) :
    0 ≤ tr (adjoint U * U) ∧ tr ((adjoint U * U)^2) ≤ ‖U‖^2 * tr (adjoint U * U) := by
  obtain ⟨b,v,hb⟩ := diagonalize (gram_sym U)
  have h (i) : 0 ≤ v i := by
    have he : ‖U (b i)‖^2 = v i := by
      rw [← real_inner_self_eq_norm_sq,← adjoint_inner_right]
      change ⟪b i,(adjoint U * U) (b i)⟫ = _
      rw [hb,real_inner_smul_right,real_inner_self_eq_norm_sq,b.orthonormal.norm_eq_one,
        one_pow,mul_one]
    exact he ▸ sq_nonneg _
  rw [hb.trace,(hb.pow 2).trace,mul_sum]
  refine ⟨sum_nonneg fun i _ => h i,sum_le_sum fun i _ => ?_⟩
  rw [sq (v i)]
  refine mul_le_mul_of_nonneg_right ?_ (h i)
  exact (le_abs_self _).trans ((hb.bound i).trans
    ((norm_mul_le _ _).trans_eq (by rw [adjoint.norm_map,sq])))

theorem ex_finite (x : ℝ) : ex x ≠ ∞ := ENNReal.ofReal_ne_top

theorem ex_zero : ex 0 = 1 := by simp [ex]

theorem ex_pos (x : ℝ) : 0 < ex x := ENNReal.ofReal_pos.mpr (exp_pos x)

theorem ex_shift {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {g : Ω → ℝ} {a b : ℝ}
    (h : (∫⁻ x, ex (g x) ∂μ) ≤ ex a) :
    (∫⁻ x, ex (b + g x) ∂μ) ≤ ex (b+a) := by
  simp only [ex_mul]
  rw [lintegral_const_mul' _ _ (ex_finite _)]
  exact mul_le_mul_right h _

/-- The squared norm estimate (97) needs only an upper bound on the
operator norm and the sum of the coordinate variances. -/
theorem norm_mgf (U : Op n) {t : ℝ} (ht : 0 ≤ t) (hu : t * ‖U‖^2 ≤ 1/4) :
    (∫⁻ z, ex (t * ‖U z‖^2) ∂stdGaussian (E n)) ≤ ex (2*t * tr (adjoint U * U)) := by
  let T := adjoint U * U
  have hc : |t| * ‖T‖ ≤ 1/4 := by
    rw [abs_of_nonneg ht]
    exact le_trans (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans_eq
      (by rw [adjoint.norm_map,sq] : ‖adjoint U‖ * ‖U‖ = ‖U‖^2)) ht) hu
  have h := ex_shift (b := t*tr T) (quadratic_mgf (gram_sym U) 0 hc)
  refine le_trans (le_of_eq ?_) (h.trans (ex_mono ?_))
  · refine lintegral_congr fun z => congrArg ex ?_
    rw [inner_zero_left,add_zero, ← real_inner_self_eq_norm_sq,← adjoint_inner_right]
    change t * ⟪z,T z⟫ = t * tr T + t * (⟪z,T z⟫ - tr T)
    ring
  · rw [norm_zero, zero_pow (by decide : 2 ≠ 0),add_zero]
    obtain ⟨hp,hd⟩ := gram_tr_bound U
    unfold T
    nlinarith [mul_le_mul_of_nonneg_left hd (sq_nonneg t),
      mul_le_mul_of_nonneg_right hu (mul_nonneg ht hp)]

end GraphClustering.Probe
end
