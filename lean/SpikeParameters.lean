module

public import SpikeTangent

/-! Choosing uniform margins from the signal strength and the second trace bound. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real InnerProductSpace ContinuousLinearMap
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
open GraphClustering.Probe
namespace GraphClustering.Spike

variable {n p : ℕ}


/-- Fixed constants, chosen before drawing any random quantities. -/
structure Choice (B ν A T s₀ L η : ℝ) : Prop where
  large : 1 ≤ B
  strength : 0 < ν
  s₀pos : 0 < s₀
  eta : 0 < η
  etaOne : η < 1
  etaA : η < A
  base : B ≤ L
  upper : B*s₀ ≤ L
  lower : B*s₀⁻¹ ≤ L
  size : B*(ν*2)*B ≤ L
  slope : L⁻¹ ≤ B⁻¹*(s₀⁻¹-s₀*(T+η))
  gap : L⁻¹ ≤ B⁻¹*(ν*(1-η)*(A-η)-s₀⁻¹)

variable {B ν A T s₀ L η : ℝ}

theorem choice_exists (hB : 1 ≤ B) (hν : 0 < ν) (hA : 0 < A) (hT : 0 < T)
    (hs : 1/(ν*A) < s₀) (hs' : s₀ < 1/√T) : ∃ L η, Choice B ν A T s₀ L η := by
  have hb := zero_lt_one.trans_le hB
  have hs₀ : 0 < s₀ := lt_trans (by positivity) hs
  have hslope : s₀*T < s₀⁻¹ := by
    have h := (lt_div_iff₀ (by positivity : 0 < √T)).mp hs'
    have h' := pow_lt_pow_left₀ h (by positivity) (by decide : (2:ℕ) ≠ 0)
    rw [mul_pow,Real.sq_sqrt hT.le,one_pow] at h'
    rw [← one_div,lt_div_iff₀ hs₀]
    linarith only [h']
  have hgap : s₀⁻¹ < ν*A := by
    rw [← one_div,div_lt_iff₀ hs₀,mul_comm]
    exact (div_lt_iff₀ (by positivity)).mp hs
  have h1 : ∀ᶠ z in 𝓝[>] (0:ℝ), s₀*(T+z) < s₀⁻¹ := by
    have hh : Continuous (fun z : ℝ => s₀*(T+z)) := by fun_prop
    exact hh.continuousWithinAt.eventually (gt_mem_nhds (by simpa only [add_zero] using hslope))
  have h2 : ∀ᶠ z in 𝓝[>] (0:ℝ), s₀⁻¹ < ν*(1-z)*(A-z) := by
    have hh : Continuous (fun z : ℝ => ν*(1-z)*(A-z)) := by fun_prop
    exact hh.continuousWithinAt.eventually (lt_mem_nhds
      (by simpa only [sub_zero,mul_one] using hgap))
  have h3 : ∀ᶠ z in 𝓝[>] (0:ℝ), z < min 1 A :=
    (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (lt_min zero_lt_one hA)))
  have h4 : ∀ᶠ z in 𝓝[>] (0:ℝ), 0 < z := self_mem_nhdsWithin
  obtain ⟨η,ha,hb',hc,hd⟩ := (h1.and (h2.and (h3.and h4))).exists
  have hm : 0 < B⁻¹*(s₀⁻¹-s₀*(T+η)) := mul_pos (by positivity) (sub_pos.mpr ha)
  have hn : 0 < B⁻¹*(ν*(1-η)*(A-η)-s₀⁻¹) := mul_pos (by positivity) (sub_pos.mpr hb')
  obtain ⟨L,hL,hU,hV,hW,hM,hN⟩ := ((eventually_ge_atTop B).and
    ((eventually_ge_atTop (B*s₀)).and ((eventually_ge_atTop (B*s₀⁻¹)).and
      ((eventually_ge_atTop (B*(ν*2)*B)).and
        ((eventually_ge_atTop (B⁻¹*(s₀⁻¹-s₀*(T+η)))⁻¹).and
          (eventually_ge_atTop (B⁻¹*(ν*(1-η)*(A-η)-s₀⁻¹))⁻¹)))))).exists
  refine ⟨L,η,hB,hν,hs₀,hd,(lt_min_iff.mp hc).1,(lt_min_iff.mp hc).2,hL,hU,hV,hW,?_,?_⟩
  · simpa only [one_div,inv_inv] using one_div_le_one_div_of_le (inv_pos.mpr hm) hM
  · simpa only [one_div,inv_inv] using one_div_le_one_div_of_le (inv_pos.mpr hn) hN

/-- Finite-sample bounds on the latent variables. The signal vector x here
has coordinates zᵢ√bᵢ in the application, without normalization by √n. -/
structure Data (B A T η : ℝ) (K : Op n) (x : E n) (w : E p) : Prop where
  npos : 0 < n
  low : (n:ℝ) ≤ B*p
  high : (p:ℝ) ≤ B*n
  symm : Probe.Sym K
  op : ‖K‖ ≤ B
  size : ‖x‖^2 ≤ B*n
  form : A-η ≤ ⟪x,K x⟫/n
  second : tr (K^2)/n ≤ T+η
  norm : |‖w‖^2/p-1| ≤ η

def aspectRoot (n p : ℕ) := √((p:ℝ)/n)
def amplitude (ν : ℝ) (n : ℕ) (w : E p) := √(ν/√((n:ℝ)*p))*‖w‖
def shift (ν : ℝ) (x : E n) (w : E p) := amplitude ν n w • x
def unit (w : E p) := ‖w‖⁻¹ • w

theorem shift_rank (ν : ℝ) (x : E n) {w : E p} (hw : w ≠ 0) :
    rankOne ℝ (shift ν x w) (unit w) = √(ν/√((n:ℝ)*p)) • rankOne ℝ x w := by
  ext1 y
  rw [rankOne_apply,shift,unit,amplitude,real_inner_smul_left,smul_smul,
    smul_apply,rankOne_apply,smul_smul]
  congr 1
  have hx := norm_ne_zero_iff.mpr hw
  field_simp

theorem amplitude_sq (hν : 0 < ν) (hn : 0 < n) (hp : 0 < p) (w : E p) :
    (amplitude ν n w)^2 = aspectRoot n p * (ν*(‖w‖^2/p)) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp
  rw [amplitude,mul_pow,Real.sq_sqrt (by positivity),aspectRoot,Real.sqrt_div hp'.le,
    Real.sqrt_mul hn'.le]
  field_simp
  rw [Real.sq_sqrt hp'.le,mul_comm]

variable {K : Op n} {x : E n} {w : E p}

namespace Choice

variable (h : Choice B ν A T s₀ L η)
include h

theorem Llarge : 1 ≤ L := h.large.trans h.base

theorem pos : 0 < B := zero_lt_one.trans_le h.large

omit h in
theorem ppos (g : Data B A T η K x w) : 0 < p := by
  by_contra! h'
  have h0 : p = 0 := by omega
  have : 0 < (n:ℝ) := by exact_mod_cast g.npos
  simpa [h0,not_le.mpr this] using g.low

theorem nonzero (g : Data B A T η K x w) : w ≠ 0 := by
  intro hw
  have hh := g.norm
  rw [hw,norm_zero,zero_pow (by decide),zero_div,zero_sub,abs_neg,abs_one] at hh
  exact (not_le.mpr h.etaOne) hh

theorem unit_norm (g : Data B A T η K x w) : ‖unit w‖ = 1 := by
  rw [unit,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (h.nonzero g))]

theorem aspect_bounds (g : Data B A T η K x w) :
    B⁻¹ ≤ aspectRoot n p ∧ aspectRoot n p ≤ B := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast g.npos
  have hb := h.pos
  have hlarge := h.large
  have hs : B ≤ B^2 := by nlinarith
  unfold aspectRoot
  constructor
  · rw [Real.le_sqrt (by positivity) (by positivity),inv_pow,← one_div,div_le_div_iff₀ (by positivity) hn,one_mul,mul_comm (p:ℝ)]
    exact g.low.trans (mul_le_mul_of_nonneg_right hs (by positivity))
  · rw [Real.sqrt_le_left hb.le,div_le_iff₀ hn]
    exact g.high.trans (mul_le_mul_of_nonneg_right hs hn.le)

theorem ratio_eq (g : Data B A T η K x w) :
    (p:ℝ)/n/(aspectRoot n p*s₀) = aspectRoot n p * s₀⁻¹ := by
  have hv : 0 < aspectRoot n p := (inv_pos.mpr h.pos).trans_le (h.aspect_bounds g).1
  have hs : (p:ℝ)/n = (aspectRoot n p)^2 := (Real.sq_sqrt (by positivity)).symm
  rw [hs]
  have := h.s₀pos
  field_simp

theorem shift_size (g : Data B A T η K x w) : ‖shift ν x w‖^2 ≤ L*n := by
  have hv := h.aspect_bounds g
  have hm : 0 ≤ aspectRoot n p := (inv_pos.mpr h.pos).le.trans hv.1
  have hb := h.pos
  have hp := h.strength
  have hw : ‖w‖^2/p ≤ 2 := by linarith only [(abs_le.mp g.norm).2,h.etaOne]
  rw [shift,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,amplitude_sq hp g.npos (ppos g)]
  calc
    _ ≤ B*(ν*2)*(B*n) := by
      have ha := hv.2
      have hs := g.size
      gcongr
    _ ≤ L*n := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h.size (by positivity)

theorem signal_gap (g : Data B A T η K x w) :
    (p:ℝ)/n/(aspectRoot n p*s₀)+L⁻¹ ≤
      ⟪shift ν x w,(positive K).C (shift ν x w)⟫/n := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast g.npos
  have hv := h.aspect_bounds g
  have hm : 0 ≤ aspectRoot n p := (inv_pos.mpr h.pos).le.trans hv.1
  have hν := h.strength
  have hw : 1-η ≤ ‖w‖^2/p := by linarith only [(abs_le.mp g.norm).1]
  have hw0 : 0 ≤ 1-η := sub_nonneg.mpr h.etaOne.le
  have ha := sub_nonneg.mpr h.etaA.le
  have hx := g.form.trans (div_le_div_of_nonneg_right (positive_form g.symm x) hn.le)
  have hp : 0 ≤ ν*(1-η)*(A-η)-s₀⁻¹ :=
    nonneg_of_mul_nonneg_right (((inv_pos.mpr (zero_lt_one.trans_le h.Llarge)).le).trans h.gap)
      (inv_pos.mpr h.pos)
  have hgap := h.gap.trans (mul_le_mul_of_nonneg_right hv.1 hp)
  rw [h.ratio_eq g,shift,map_smul,real_inner_smul_left,real_inner_smul_right,← mul_assoc,
    ← sq,amplitude_sq hν g.npos (ppos g),mul_div_assoc]
  calc
    _ ≤ aspectRoot n p*(ν*(1-η))*(A-η) := by linarith only [hgap]
    _ ≤ _ := by gcongr

theorem trace_gap (g : Data B A T η K x w) :
    L⁻¹ ≤ (p:ℝ)/n/(aspectRoot n p*s₀) -
      aspectRoot n p*s₀*(tr ((positive K).C^2)/n) := by
  have hv := h.aspect_bounds g
  have hm : 0 ≤ aspectRoot n p := (inv_pos.mpr h.pos).le.trans hv.1
  have hp : 0 ≤ s₀⁻¹-s₀*(T+η) :=
    nonneg_of_mul_nonneg_right (((inv_pos.mpr (zero_lt_one.trans_le h.Llarge)).le).trans h.slope)
      (inv_pos.mpr h.pos)
  have hgap := h.slope.trans (mul_le_mul_of_nonneg_right hv.1 hp)
  have hh := (div_le_div_of_nonneg_right (positive_second g.symm)
    (show (0:ℝ) ≤ n by positivity)).trans g.second
  rw [h.ratio_eq g]
  linarith only [hgap,mul_le_mul_of_nonneg_left hh (mul_nonneg hm h.s₀pos.le)]

theorem bounds (g : Data B A T η K x w) :
    Bounds L p (positive K) (aspectRoot n p*s₀) (shift ν x w) := by
  obtain ⟨hl,hu⟩ := h.aspect_bounds g
  have hp := (inv_pos.mpr h.pos).trans_le hl
  have hs := h.s₀pos
  have hlow : (aspectRoot n p)⁻¹ ≤ B := by
    simpa only [one_div,inv_inv] using one_div_le_one_div_of_le (inv_pos.mpr h.pos) hl
  refine ⟨h.Llarge,g.npos,ppos g,
    g.high.trans (mul_le_mul_of_nonneg_right h.base (by positivity)),mul_pos hp hs,
    (mul_le_mul_of_nonneg_right hu hs.le).trans h.upper,?_,
    fun i => (positive_le g.symm i).trans (g.op.trans h.base),h.shift_size g,
    h.trace_gap g,h.signal_gap g⟩
  rw [mul_inv]
  exact (mul_le_mul_of_nonneg_right hlow (by positivity)).trans h.lower

end Choice

end GraphClustering.Spike
end
