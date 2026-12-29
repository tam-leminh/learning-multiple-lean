module

public import ProbeScalar
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Concentration of a Gaussian quadratic form with an arbitrary linear shift.
The dimension may vary within a fixed linear envelope. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real GraphClustering.Probe
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Spike

variable {n p : ℕ} {L ε a : ℝ}

theorem trace_square_le {T : Op p} (hT : Sym T) :
    tr (T^2) ≤ (p:ℝ)*‖T‖^2 := by
  obtain ⟨b,v,hb⟩ := diagonalize hT
  rw [(hb.pow 2).trace]
  calc
    _ ≤ ∑ _ : Fin p, ‖T‖^2 := by
      refine sum_le_sum fun i _ => ?_
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (v i)) (hb.bound i) 2
    _ = _ := by simp

/-- The exponential decay constant is chosen before either dimension and
before the operator and the linear term. -/
theorem gaussian_quadratic_exp (hL : 1 ≤ L) (he : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ ∀ n p : ℕ, (p:ℝ) ≤ L*n → ∀ (T : Op p) (l : E p),
      Sym T → ‖T‖ ≤ L → ‖l‖^2 ≤ L*n →
      (stdGaussian (E p)).real {g | ε*n < |⟪g,T g⟫ - tr T + ⟪l,g⟫|} ≤
        2 * exp (-a*n) := by
  let A := 4*L^3 + L
  have hL' := zero_lt_one.trans_le hL
  have hA : 0 < A := by unfold A; positivity
  let t := min (1/(4*L)) (ε/(2*A))
  have ht : 0 < t := by unfold t; positivity
  have htL : t*L ≤ 1/4 := by
    have hu : t ≤ 1/(4*L) := min_le_left _ _
    linarith only [(le_div_iff₀ (by positivity : 0 < 4*L)).mp hu]
  have htA : t*A ≤ ε/2 := by
    have hu : t ≤ ε/(2*A) := min_le_right _ _
    linarith only [(le_div_iff₀ (by positivity : 0 < 2*A)).mp hu]
  refine ⟨t*ε/2,by positivity,?_⟩
  intro n p hp T l hT hT' hl
  have htrace : tr (T^2) ≤ (L*n)*L^2 := (trace_square_le hT).trans
    (mul_le_mul hp (pow_le_pow_left₀ (norm_nonneg _) hT' 2)
      (sq_nonneg _) (by positivity))
  have hvar : 4 * tr (T^2) + ‖l‖^2 ≤ A*n := by
    unfold A
    linarith only [htrace,hl]
  have hg : Measurable (fun g : E p => ⟪g,T g⟫ - tr T + ⟪l,g⟫) := by fun_prop
  have hb : stdGaussian (E p) {g | ε*n ≤ |⟪g,T g⟫ - tr T + ⟪l,g⟫|} ≤
      2 * ex (-(t*ε/2)*n) := by
    refine ex_abs_tail (a := t^2 * (4 * tr (T^2) + ‖l‖^2)) hg ht ?_ ?_
    · intro u hu
      have ht' : |u| * ‖T‖ ≤ 1/4 := by
        rw [hu]
        exact (mul_le_mul_of_nonneg_left hT' ht.le).trans htL
      rw [← hu,sq_abs]
      exact quadratic_mgf hT l ht'
    · linarith only [mul_le_mul_of_nonneg_left hvar (sq_nonneg t),
        mul_le_mul_of_nonneg_right htA (show 0 ≤ t*(n:ℝ) by positivity)]
  have h := (measure_mono (show {g | ε*n < |⟪g,T g⟫ - tr T + ⟪l,g⟫|} ⊆
    {g | ε*n ≤ |⟪g,T g⟫ - tr T + ⟪l,g⟫|} from fun g hg =>
      (show ε*n < |⟪g,T g⟫ - tr T + ⟪l,g⟫| from hg).le)).trans hb
  refine (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).mp ?_
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  exact h

theorem gaussian_decay (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, 2 * exp (-a*n) ≤ 1/(n:ℝ)^4 := by
  have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
    ((4:ℕ):ℝ) a ha).comp tendsto_natCast_atTop_atTop).const_mul 2
  rw [mul_zero] at h
  filter_upwards [h.eventually_le_const zero_lt_one,eventually_gt_atTop 0] with n hn hn'
  simp only [Function.comp_apply,Real.rpow_natCast] at hn
  rw [le_div_iff₀ (by positivity)]
  linarith only [hn]

theorem gaussian_quadratic_tail (hL : 1 ≤ L) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, (p:ℝ) ≤ L*n → ∀ (T : Op p) (l : E p),
      Sym T → ‖T‖ ≤ L → ‖l‖^2 ≤ L*n →
      (stdGaussian (E p)).real {g | ε*n < |⟪g,T g⟫ - tr T + ⟪l,g⟫|} ≤ 1/(n:ℝ)^4 := by
  obtain ⟨a,ha,h⟩ := gaussian_quadratic_exp hL he
  filter_upwards [gaussian_decay ha] with n hn
  intro p hp T l hT hT' hl
  exact (h n p hp T l hT hT' hl).trans hn

theorem gaussian_linear_tail (hL : 1 ≤ L) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, (p:ℝ) ≤ L*n → ∀ l : E p,
      ‖l‖^2 ≤ L*n →
      (stdGaussian (E p)).real {g | ε*n < |⟪l,g⟫|} ≤ 1/(n:ℝ)^4 := by
  filter_upwards [gaussian_quadratic_tail hL he] with n hn
  intro p hp l hl
  have hT : Sym (0 : Op p) := by intro x y; simp
  simpa using hn p hp 0 l hT (by simpa using zero_le_one.trans hL) hl

theorem gaussian_norm_tail (hL : 1 ≤ L) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, (p:ℝ) ≤ L*n →
      (stdGaussian (E p)).real {g | ε*n < |‖g‖^2 - (p:ℝ)|} ≤ 1/(n:ℝ)^4 := by
  filter_upwards [gaussian_quadratic_tail hL he] with n hn
  intro p hp
  have hT : Sym (1 : Op p) := by intro x y; rfl
  have hT' : ‖(1 : Op p)‖ ≤ L := by
    refine le_trans ?_ hL
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun z => by simp)
  simpa only [show ∀ g : E p, (1 : Op p) g = g from fun _ => rfl,real_inner_self_eq_norm_sq,tr_one,
    Fintype.card_fin,inner_zero_left,add_zero] using
    hn p hp 1 0 hT hT' (by rw [norm_zero,zero_pow (by decide : 2 ≠ 0)]; exact (Nat.cast_nonneg _).trans hp)

/-- A deterministic translation of squared norm O(n) adds the deterministic
quadratic term to the center. -/
theorem gaussian_shifted_tail (hL : 1 ≤ L) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, (p:ℝ) ≤ L*n → ∀ (T : Op p) (x : E p),
      Sym T → ‖T‖ ≤ L → ‖x‖^2 ≤ L*n →
      (stdGaussian (E p)).real
        {g | ε*n < |⟪g+x,T (g+x)⟫ - tr T - ⟪x,T x⟫|} ≤ 1/(n:ℝ)^4 := by
  let K := max L (4*L^3)
  have hk : L ≤ K := le_max_left _ _
  filter_upwards [gaussian_quadratic_tail (hL.trans hk) he] with n hn
  intro p hp T x hT hT' hx
  have hkn := mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α := ℝ) n)
  have hnorm : ‖(2:ℝ) • T x‖^2 ≤ K*n := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 2),mul_pow]
    have hm := (T.le_opNorm x).trans (mul_le_mul_of_nonneg_right hT' (norm_nonneg x))
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hm 2)
      (sq_nonneg _)) ?_
    rw [mul_pow]
    refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx (sq_nonneg L))
      (sq_nonneg _)) ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (le_max_right L (4*L^3))
      (Nat.cast_nonneg n))
    ring
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _))
    (hn p (hp.trans hkn) T ((2:ℝ) • T x) hT (hT'.trans hk) hnorm)
  intro g hg
  have heq : ⟪g+x,T (g+x)⟫ - tr T - ⟪x,T x⟫ =
      ⟪g,T g⟫ - tr T + ⟪(2:ℝ) • T x,g⟫ := by
    rw [map_add,inner_add_left,inner_add_right,inner_add_right,real_inner_smul_left,
      real_inner_comm (T x) g,sym_inner hT x g]
    ring
  change ε*n < |⟪g+x,T (g+x)⟫ - tr T - ⟪x,T x⟫| at hg
  rwa [heq] at hg

end GraphClustering.Spike
end
