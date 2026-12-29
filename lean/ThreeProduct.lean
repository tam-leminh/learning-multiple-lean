module

public import ThreeForm
public import ProbeTune
public import AngleMean

/-! Conditional Gaussian moment at fixed latent directions. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real InnerProductSpace ContinuousLinearMap GraphClustering.Probe GraphClustering.Angular
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Three

variable {n p : ℕ}
variable (r : Rows n) (θ ϕ : Law)
variable {K : ℝ} {z : E n} {w : E p}
variable {b : ℝ} {v : E p}


structure Sizing (n p : ℕ) (b K : ℝ) : Prop extends Side n p b where
  big : 1 ≤ b
  three : 3 ≤ p
  pos : 0 < K
  rows : K ≤ √n
  cols : K ≤ √p

def M (w : E p) (z : E n) := feature θ.ν (scaleRows r θ z) w

def tilt (w v : E p) (z : E n) :=
  coeff n θ.ν ϕ.ν w v • scaleRows r ϕ (scaleRows r θ z)

theorem mean_pair (w v : E p) (x z : E n) :
    ⟪M r θ w x, M r ϕ v z⟫ = ⟪tilt r θ ϕ w v x,z⟫ := by
  rw [M,M,pair_feature,tilt,real_inner_smul_left,← sym_inner
    (show Probe.Sym (scaleRows r ϕ) from diag_sym _)]

theorem tilt_sq (hn : 0 < n) (w v : E p) (x : E n) :
    ‖tilt r θ ϕ w v x‖^2 =
      ‖U w‖^2*‖U v‖^2 * (θ.ν*⟪X r θ x,H r ϕ (X r θ x)⟫) * scaled w v ^ 2 := by
  rw [tilt,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  apply mul_left_cancel₀ (show (n:ℝ) ≠ 0 by positivity)
  rw [← mul_assoc,coeff_sq w v θ.positive.le ϕ.positive.le hn]
  unfold U
  linear_combination θ.ν * ‖(√p)⁻¹ • w‖^2 * ‖(√p)⁻¹ • v‖^2 *
    scaled w v ^ 2 * (signal_cross r θ ϕ x)

theorem radial_factor {a d s t δ ε : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 2)
    (hd : 0 ≤ d) (hd' : d ≤ 2) (h₁ : a-1 ≤ δ) (h₂ : d-1 ≤ δ)
    (hδ : 0 ≤ δ) (ht : 0 ≤ t) (ht' : t ≤ 1) (hs : s-t ≤ ε) (he : 0 ≤ ε) :
    a*d*s ≤ t + (3*δ+4*ε) := by
  have h : a*d ≤ 4 := by nlinarith [mul_le_mul ha' hd' hd (by norm_num)]
  nlinarith only [mul_le_mul_of_nonneg_left hs (mul_nonneg ha hd),
    mul_le_mul_of_nonneg_right h he,
    mul_le_mul_of_nonneg_right (show a*d-1 ≤ 3*δ by
      nlinarith [mul_le_mul_of_nonneg_left h₂ ha,mul_le_mul_of_nonneg_right ha' hδ]) ht,
    mul_le_mul_of_nonneg_left ht' (show 0 ≤ δ by positivity)]

def slack (b K : ℝ) := 3*b*K+48*K
def angularGain (θ ϕ : Law) (b K : ℝ) (n : ℕ) (y : ℝ) :=
  (dot θ.f ϕ.f + slack b K / √n) * y^2 / 2

theorem Radial.two (hw : Radial K w) (hp : 0 < p) (ht : K ≤ √p) : ‖U w‖^2 ≤ 2 := by
  have hh := ((abs_le.mp (hw.sq hp)).2).trans
    ((div_le_one (by positivity : 0 < √p)).mpr ht)
  linarith

theorem tilt_bound (s : Sizing n p b K) (hw : Keep r θ K w z) (hv : Radial K v) :
    ‖tilt r θ ϕ w v z‖^2/2 ≤ angularGain θ ϕ b K n (scaled w v) := by
  have hb := s.big
  have hk := s.pos
  have ha := hw.1.compare s.hn s.hp hb s.aspect hk.le
  have hd := hv.compare s.hn s.hp hb s.aspect hk.le
  have hf := dot_signal r θ ϕ s.hn hw.2
  have h := radial_factor (sq_nonneg _) (hw.1.two s.hp s.cols)
    (sq_nonneg _) (hv.two s.hp s.cols) (abs_le.mp ha).2 (abs_le.mp hd).2
    (by positivity) (gap_bound θ ϕ).1 (gap_bound θ ϕ).2 (abs_le.mp hf).2 (by positivity)
  rw [tilt_sq r θ ϕ s.hn,angularGain,slack]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact h.trans_eq (by ring)

theorem conditional_exp (s : Sizing n p b K) (hw : Keep r θ K w z) (hv : Radial K v) :
    (∫⁻ x, ex ⟪M r θ w z,M r ϕ v x⟫ ∂stdGaussian (E n)) ≤
      ex (angularGain θ ϕ b K n (scaled w v)) := by
  simp only [mean_pair]
  rw [linear_exp]
  exact ex_mono (tilt_bound r θ ϕ s hw hv)

end GraphClustering.Three
end
