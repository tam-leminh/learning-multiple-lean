module

public import ProbeStoppedEnergy

/-! Uniform one-step Gaussian deviations at the scale of a query. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real InnerProductSpace ContinuousLinearMap
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Probe

variable {n p i : ℕ}
variable (d : Regime n p)
variable {k : ℕ}

def tiltSize (L D ε : ℝ) := ε/(32*L^2*D^4)
def stepRate (L D ε : ℝ) := tiltSize L D ε * ε / (4*L)

theorem tilt_pos : 0 < tiltSize d.L d.D d.ε := by
  have := d.epos
  have := d.Dpos
  have := d.Lpos
  unfold tiltSize
  positivity

theorem tilt_spec :
    let b := tiltSize d.L d.D d.ε
    b*d.D^4 ≤ 1/4 ∧ b*d.D^2 ≤ 1/4 ∧ b*d.L^2 ≤ 1/2 ∧ b*(4*d.L+1) ≤ d.ε/4 := by
  have hL := d.Lpos
  have hD := d.Dpos
  have he := d.epos
  have h₁ : 1 ≤ d.D^4 := one_le_pow₀ d.Dbig
  have h₂ : 1 ≤ d.L^2 := one_le_pow₀ d.Lone
  have h : tiltSize d.L d.D d.ε * (d.L^2*d.D^4) = d.ε/32 := by
    unfold tiltSize
    field_simp
  have ht := tilt_pos d
  have hp : tiltSize d.L d.D d.ε * d.D^4 ≤ d.ε/32 :=
    (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) h₂) ht.le).trans_eq h
  have hq : tiltSize d.L d.D d.ε * d.L^2 ≤ d.ε/32 :=
    (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) h₁) ht.le).trans_eq h
  have hd : d.D^2 ≤ d.D^4 := pow_le_pow_right₀ d.Dbig (by decide)
  have hm : 4*d.L + 1 ≤ d.L^2 := by nlinarith [d.Lbig]
  exact ⟨hp.trans (by linarith [d.esmall]),
    (mul_le_mul_of_nonneg_left hd ht.le).trans (hp.trans (by linarith [d.esmall])),
    hq.trans (by linarith [d.esmall]),
    (mul_le_mul_of_nonneg_left hm ht.le).trans (hq.trans (by linarith))⟩

def failPower := -stepRate d.L d.D d.ε * n * d.ξ^2 * d.r^2

theorem tilt_to_fail (hk : (n:ℝ) ≤ d.L*k) :
    -(tiltSize d.L d.D d.ε * d.ε/4) * k * d.ξ^2 * d.r^2 ≤ failPower d := by
  have hl := d.Lpos
  have he := d.epos
  have hb := tilt_pos d
  unfold failPower stepRate
  have ht : 0 ≤ stepRate d.L d.D d.ε := by unfold stepRate; positivity
  calc
    _ = -stepRate d.L d.D d.ε * (d.L*k) * d.ξ^2 * d.r^2 := by
      unfold stepRate
      field_simp
    _ ≤ _ := by
      unfold stepRate at *
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonpos_left hk (neg_nonpos.mpr ht)) (sq_nonneg _)) (sq_nonneg _)

theorem tilt_to_fail' (hk : (n:ℝ) ≤ d.L*k) :
    -(tiltSize d.L d.D d.ε * d.ε/4) * k * d.r^2 ≤ failPower d := by
  have he := d.epos
  have hb := tilt_pos d
  refine le_trans ?_ (tilt_to_fail d hk)
  have hx : d.ξ^2 ≤ 1 := pow_le_one₀ d.xpos.le d.xsmall
  exact mul_le_mul_of_nonneg_right (le_mul_of_le_one_right (by
    exact mul_nonpos_of_nonpos_of_nonneg (by exact neg_nonpos.mpr (by positivity))
      (by positivity)) hx) (sq_nonneg _)

theorem scalar_tail (hk : (n:ℝ) ≤ d.L*k) (hk' : 0 < k) {l : E k} (hl : ‖l‖ ≤ d.L) :
    stdGaussian (E k) {z | d.ξ*d.r ≤ |⟪l,gnoise z⟫|} ≤ 2 * ex (failPower d) := by
  let b := tiltSize d.L d.D d.ε
  have hb : 0 < b := tilt_pos d
  have hξ := d.xpos
  have hr := d.rpos
  have hk₀ : (0:ℝ) < k := by exact_mod_cast hk'
  have hm : Measurable (fun z : E k => ⟪l,gnoise z⟫) := by unfold gnoise; fun_prop
  refine ex_abs_tail hm (a := (b*k*d.ξ*d.r)^2 * (d.L^2/k))
    (t := b*k*d.ξ*d.r) (by positivity) ?_ ?_
  · intro t ht
    have h := linear_mgf ((√k)⁻¹ • l) t
    simp only [real_inner_smul_left] at h
    simp only [gnoise,real_inner_smul_right]
    refine h.trans (ex_mono ?_)
    rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,inv_pow,Real.sq_sqrt hk₀.le,
      ← sq_abs t,ht,div_eq_inv_mul]
    gcongr
  · refine le_trans ?_ (tilt_to_fail d hk)
    have hb' : b * d.L^2 ≤ 1/2 := (tilt_spec d).2.2.1
    have h : b*d.L^2 + d.ε/4 ≤ 1 := by linarith [d.esmall]
    change _ ≤ -(b*d.ε/4)*k*d.ξ^2*d.r^2
    field_simp
    linarith

theorem quad_tail (hk : (n:ℝ) ≤ d.L*k) (hk' : 0 < k) {T : Op k} (hT : Sym T)
    (ho : d.r * ‖T‖ ≤ d.D^2) (ht : tr (T^2) ≤ d.L*k) {l : E k} (hl : ‖l‖ ≤ 1) :
    stdGaussian (E k) {z | d.ε*d.r/2 ≤ |centered T l z|} ≤ 2 * ex (failPower d) := by
  let b := tiltSize d.L d.D d.ε
  have hb : 0 < b := tilt_pos d
  have hr := d.rpos
  have hk₀ : (0:ℝ) < k := by exact_mod_cast hk'
  have hm : Measurable (centered T l) := by unfold centered gnoise; fun_prop
  refine ex_abs_tail hm (a := (b*k*d.r)^2 * ((4*d.L+1)/k))
    (t := b*k*d.r) (by positivity) ?_ ?_
  · intro t he
    have hc : |t| * ‖T‖ ≤ k/4 := by
      rw [he]
      calc
        _ = (b*(d.r * ‖T‖))*k := by ring
        _ ≤ 1/4*(k:ℝ) := mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_left ho hb.le).trans (tilt_spec d).2.1) hk₀.le
        _ = _ := by ring
    refine (normalized_mgf hT l hk' hc).trans (ex_mono ?_)
    rw [← sq_abs t,he]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) hl 2) hk₀.le]
  · refine le_trans ?_ (tilt_to_fail' d hk)
    have h : b*(4*d.L+1) ≤ d.ε/4 := (tilt_spec d).2.2.2
    change _ ≤ -(b*d.ε/4)*k*d.r^2
    field_simp
    linarith

theorem Regime.self_aspect : (n:ℝ) ≤ d.L*n :=
  le_mul_of_one_le_left (by positivity) d.Lone

theorem large_norm_tail {U : Op n} (ho : d.r * ‖U‖ ≤ d.D^2)
    (ht : tr (adjoint U * U) ≤ d.L*n) :
    stdGaussian (E n) {z | d.L ≤ ‖U (gnoise z)‖} ≤ ex (failPower d) := by
  let b := tiltSize d.L d.D d.ε
  have hb : 0 < b := tilt_pos d
  have hr := d.rpos
  have hL := d.Lpos
  have hn : (0:ℝ) < n := by exact_mod_cast d.npos
  have hu : b*d.r^2 * ‖U‖^2 ≤ 1/4 := by
    rw [mul_assoc,← mul_pow]
    have h : (d.r * ‖U‖)^2 ≤ d.D^4 := by
      rw [show d.D^4 = (d.D^2)^2 by ring]
      gcongr
    exact (mul_le_mul_of_nonneg_left h hb.le).trans (tilt_spec d).1
  have hc := norm_mgf U (by positivity) hu
  have hm : Measurable (fun z => b*d.r^2 * ‖U z‖^2) := by fun_prop
  refine (measure_mono ?_).trans (ex_tail hm (b := b*d.r^2 * (d.L^2*n)) hc ?_)
  · intro z hz
    change d.L ≤ ‖U (gnoise z)‖ at hz
    have hh := pow_le_pow_left₀ hL.le hz 2
    rw [gnoise,map_smul,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,inv_pow,
      Real.sq_sqrt hn.le,← div_eq_inv_mul,le_div_iff₀ hn] at hh
    exact mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ b*d.r^2)
  · refine le_trans ?_ (tilt_to_fail' d d.self_aspect)
    have h : 2*d.L + d.ε/4 ≤ d.L^2 := by nlinarith [d.Lbig,d.esmall]
    change _ ≤ -(b*d.ε/4)*n*d.r^2
    nlinarith only [mul_le_mul_of_nonneg_left ht (show 0 ≤ 2*b*d.r^2 by positivity),
      mul_le_mul_of_nonneg_right h (show 0 ≤ b*d.r^2*n by positivity)]

end GraphClustering.Probe
end
