module

public import ProbeProjection

/-! Deterministic remainder of the two shifted multiplications. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real InnerProductSpace ContinuousLinearMap
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Probe

variable {n p i : ℕ}


theorem denominator_bounds {u v b w : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1/4)
    (hv : |v-1| ≤ u) (hb : |b-1| ≤ u) (hw : 0 ≤ w) (hw' : w ≤ u) :
    |b⁻¹-1| ≤ 2*u ∧ |(1-w)/(v*b)-1| ≤ 16*u := by
  obtain ⟨v₀,v₁⟩ := abs_le.mp hv
  obtain ⟨b₀,b₁⟩ := abs_le.mp hb
  have hb' : 0 < b := by linarith
  have hv' : 0 < v := by linarith
  have hP : 1/4 ≤ v*b := by
    nlinarith [mul_le_mul (show 1/2 ≤ v by linarith)
      (show 1/2 ≤ b by linarith) (by norm_num) hv'.le]
  have ha : |v*b - 1| ≤ 3*u := by
    rw [show v*b - 1 = (v-1)*b + (b-1) by ring]
    refine (abs_add_le _ _).trans ((add_le_add ?_ hb).trans (show u*2 + u ≤ 3*u by linarith))
    rw [abs_mul,abs_of_pos hb']
    exact mul_le_mul hv (by linarith) hb'.le hu
  constructor
  · rw [abs_le]
    constructor <;> field_simp <;> nlinarith
  · rw [abs_le] at ha ⊢
    have h := mul_le_mul_of_nonneg_left hP hu
    constructor <;> field_simp <;> linarith

theorem remainder_bound {u L v b w D σ τ h g f t R : ℝ} (hu : 0 ≤ u)
    (hu' : u ≤ 1/4) (hL : 1 ≤ L) (hR : |R| ≤ L)
    (hv : |v-1| ≤ u) (hb : |b-1| ≤ u) (hw : 0 ≤ w) (hw' : w ≤ u)
    (hD : D = (1-w)/(v*b)) (hσ : σ ∈ Set.Icc (0:ℝ) 2) (hτ : |τ-σ| ≤ u)
    (hg : |g| ≤ t) (hf : |f| ≤ t) :
    |b⁻¹*f + D*(R*g + h*τ) - σ*h - (R*g+f)| ≤ 64*L*u*(|h|+t) := by
  have hl : 0 ≤ L := by linarith
  have ht := (abs_nonneg g).trans hg
  obtain ⟨hk,hd⟩ := denominator_bounds hu hu' hv hb hw hw'
  rw [← hD] at hd
  have hτ' : |τ| ≤ 3 := by
    rw [abs_le] at hτ ⊢
    constructor <;> linarith [hσ.1,hσ.2]
  have he : |D*τ-σ| ≤ 49*u := by
    rw [show D*τ-σ = (D-1)*τ+(τ-σ) by ring]
    refine (abs_add_le _ _).trans ((add_le_add ?_ hτ).trans
      (show 16*u*3+u ≤ 49*u by linarith))
    rw [abs_mul]
    exact mul_le_mul hd hτ' (abs_nonneg _) (by positivity)
  rw [show b⁻¹*f + D*(R*g + h*τ) - σ*h - (R*g+f) =
    (b⁻¹-1)*f + (D-1)*R*g + h*(D*τ-σ) by ring]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  simp only [abs_mul]
  refine (add_le_add
    (add_le_add (mul_le_mul hk hf (abs_nonneg _) (by positivity))
      (mul_le_mul (mul_le_mul hd hR (abs_nonneg _) (by positivity))
        hg (abs_nonneg _) (by positivity)))
    (mul_le_mul_of_nonneg_left he (abs_nonneg _))).trans ?_
  nlinarith only [mul_le_mul_of_nonneg_right hL (mul_nonneg hu ht),
    mul_le_mul_of_nonneg_right hL (mul_nonneg hu (abs_nonneg h)),
    mul_nonneg hu ht,mul_nonneg hu (abs_nonneg h)]

variable {d : Regime n p} {s z : Hist n p}

theorem Good.identity (hg : Good d i s z) (hm : Move d i s z)
    (hs : Ready i s) (h : Active d i s) :
    align d.a (i+1) z =
      ‖B z i‖⁻¹ * ⟪d.a.t,rowNoise d.a i s z⟫ +
      (1-spent d.a i s)/(‖raw d.K i s z‖ * ‖B z i‖) *
      (d.a.right * ⟪d.a.s,colNoise d.a d.K i s z⟫ + align d.a i s * gain d.a d.K i s) := by
  have he : B z i = rowNoise d.a i s z +
      (d.a.right*hit d.a i z) • rightP i s d.a.t := (sub_add_cancel _ _).symm
  have hv : ⟪d.a.s,raw d.K i s z⟫ =
      ⟪d.a.s,colNoise d.a d.K i s z⟫ +
        (d.a.left * align d.a i s)*⟪d.a.s,compK d.K i s d.a.s⟫ := by
    rw [raw_decomp,colShift,inner_add_right,real_inner_smul_right]
  have hb : ⟪d.a.t,B z i⟫ =
      ⟪d.a.t,rowNoise d.a i s z⟫ + (d.a.right*hit d.a i z) * (1-spent d.a i s) := by
    exact (congrArg (fun x => ⟪d.a.t,x⟫) he).trans
      (by rw [inner_add_right,real_inner_smul_right,spent_inner d.a i s hs d.unit])
  rw [align,hg.q hm (hg.control hm hs h) h,real_inner_smul_right,hb,hit,hg.w hm,
    real_inner_smul_right,hv,gain,Spike.rate,← left_right d.a d.npos d.ppos,
    div_eq_mul_inv,mul_inv]
  ring

theorem Good.recursion (hg : Good d i s z) (hm : Move d i s z)
    (hs : Ready i s) (h : Active d i s) :
    |align d.a (i+1) z - d.σ*align d.a i s - ζ d i s z| ≤
      64*d.L*d.ε*d.r*(|align d.a i s|+d.ξ*d.r) := by
  rw [hg.identity hm hs h,ζ,ite_eq_left h,mul_assoc (64*d.L)]
  exact remainder_bound (mul_nonneg d.epos.le d.rpos.le) d.rerr d.Lone d.right hg.1.1
    (hg.bnorm (hg.control hm hs h) h) (spent_nonneg d.a i s)
    (h.primary.2.trans (mul_le_mul_of_nonneg_right d.ksmall d.rpos.le))
    rfl d.sig h.close hg.1.2.1 hg.2.1

end GraphClustering.Probe
end
