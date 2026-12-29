module

public import AngleRay
public import AngleTilt

/-! Uniform quartic decay for the angular change of variable. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real InnerProductSpace ContinuousLinearMap GraphClustering.Probe
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Angular

variable {n p : ℕ}
variable {P R y x : ℝ}


theorem log_upper (hx : 0 ≤ x) (hx' : x < 1) : log (1-x) ≤ -x - x^2/2 := by
  let f (z : ℝ) := log (1-z) + z + z^2/2
  have hd {z : ℝ} (hz : z < 1) : HasDerivAt f (-z^2/(1-z)) z := by
    have h := sub_pos.mpr hz
    have he := ((((hasDerivAt_id' z).const_sub 1).log h.ne').add (hasDerivAt_id' z)).add
      (((hasDerivAt_id' z).pow 2).div_const 2)
    convert he using 1
    norm_num
    field_simp
    ring
  have ha : AntitoneOn f (Set.Iio 1) :=
    antitoneOn_of_deriv_nonpos (convex_Iio _) (fun z hz => (hd hz).continuousAt.continuousWithinAt)
      (fun z hz => (hd (interior_subset hz)).differentiableAt.differentiableWithinAt)
      (fun z hz => by
        have h : z < 1 := interior_subset hz
        rw [(hd h).deriv]
        exact div_nonpos_of_nonpos_of_nonneg (by simp [sq_nonneg]) (sub_pos.mpr h).le)
  have h := ha (show (0:ℝ) ∈ Set.Iio 1 by simp) (Set.mem_Iio.mpr hx') hx
  simp only [f,sub_zero,log_one,zero_pow (by decide : 2 ≠ 0),zero_div] at h
  linarith

def cone (P y : ℝ) := y^2/(P-y^2)
def decay (P y : ℝ) := 3 - y^2/2 - y^4/(4*P)

theorem cone_pos (hy : y ∈ band P) : 0 ≤ cone P y :=
  div_nonneg (sq_nonneg _) (inside hy).le

theorem cone_eq (hy : y ∈ band P) : 1+cone P y = P/(P-y^2) := by
  have := inside hy
  unfold cone
  field_simp
  ring

theorem exponent_le (hp : 3 ≤ P) (hy : y ∈ band P) :
    log (1+cone P y) + (P-1)*(-log (1+cone P y)/2) ≤ decay P y := by
  have hp' : 0 < P := by linarith
  have hm := inside hy
  have hl : y^2/P < 1 := (div_lt_one hp').mpr (by linarith)
  have hx : 0 ≤ y^2/P := by positivity
  have he : log (1+cone P y) = -log (1-y^2/P) := by
    rw [← neg_inj,neg_neg,← log_inv,cone_eq hy,inv_div]
    congr 1
    rw [sub_div,div_self hp'.ne']
  rw [he]
  let x := y^2/P
  calc
    _ = (P-3)/2 * log (1-x) := by ring
    _ ≤ (P-3)/2 * (-x-x^2/2) := mul_le_mul_of_nonneg_left (log_upper hx hl) (by linarith)
    _ = 3/2*x + 3/4*x^2 - y^2/2 - y^4/(4*P) := by unfold x; field_simp; ring
    _ ≤ _ := by unfold decay; change x < 1 at hl; change 0 ≤ x at hx; nlinarith

theorem pdf_bound (x : ℝ) : gaussianPDF 0 1 x ≤ ex (-x^2/2) := by
  have hp : 1 ≤ √(2*π) := by
    exact (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith [Real.two_le_pi])
  simp only [gaussianPDF_def,gaussianPDFReal_def,NNReal.coe_one,mul_one,sub_zero,ex]
  exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (exp_pos _).le
    (inv_le_one_of_one_le₀ hp))

theorem slope_bound (hp : 0 < P) (hR : 0 ≤ R) (hy : y ∈ band P)
    (hs : √(R^2+(coordAt P R y)^2) ≤ 2*√P) :
    |slopeAt P R y| ≤ 2*(1+cone P y) := by
  rcases hR.eq_or_lt with he|h
  · rw [← he,slopeAt,zero_mul,zero_div,abs_zero]; linarith [cone_pos hy]
  have h₁ := inside hy
  rw [length_at hp h hy,mul_div_right_comm] at hs
  have hh := le_of_mul_le_mul_right hs (Real.sqrt_pos.mpr hp)
  rw [slopeAt,abs_of_pos (by positivity),cone_eq hy]
  calc
    _ = R/√(P-y^2)*(P/(P-y^2)) := by
      rw [pow_succ (√(P-y^2)) 2,Real.sq_sqrt h₁.le]
      rw [div_mul_div_comm,mul_comm (P-y^2)]
    _ ≤ _ := mul_le_mul_of_nonneg_right hh (by positivity)

def upperMass (P R y : ℝ) :=
  2 * ex (log (1+cone P y)) * ex (-cone P y/2*R^2)

theorem ray_bound (hp : 0 < P) (hR : 0 ≤ R) (hy : y ∈ band P)
    (hs : √(R^2+(coordAt P R y)^2) ≤ 2*√P) :
    rayMass P R y ≤ upperMass P R y := by
  have h₁ := inside hy
  have he : -(coordAt P R y)^2/2 = -cone P y/2 * R^2 := by
    rw [coordAt,div_pow,Real.sq_sqrt h₁.le,cone]
    ring
  have ha : ENNReal.ofReal |slopeAt P R y| ≤ 2*ex (log (1+cone P y)) := by
    have hc := cone_pos hy
    rw [ex,exp_log (by linarith),← ENNReal.ofReal_ofNat (n := 2),
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (slope_bound hp hR hy hs)
  rw [upperMass,← he]
  exact mul_le_mul' ha (pdf_bound _)

theorem upperMass_int {u : E p} (hu : ‖u‖ = 1) (hp : 3 ≤ p) (hy : y ∈ band p) :
    (∫⁻ g, upperMass p ‖across u g‖ y ∂stdGaussian (E p)) ≤ 2*ex (decay p y) := by
  unfold upperMass
  rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (by simp) (ex_finite _)),
    across_length hu (cone_pos hy),mul_assoc,← ex_mul]
  exact mul_le_mul_right (ex_mono (exponent_le (by exact_mod_cast hp) hy)) _

end GraphClustering.Angular
end
