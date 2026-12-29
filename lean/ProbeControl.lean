module

public import ProbeEvent
public import ProbeZeta

/-! On a good step, bound the new frame column in the three directions
needed to control the projections. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real InnerProductSpace ContinuousLinearMap
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Probe

variable {n p i : ℕ}
variable {d : Regime n p} {s z : Hist n p}


def Move (d : Regime n p) (i : ℕ) (s z : Hist n p) :=
  ∃ x y, z = spikeDraw d.a d.K i s x y

theorem trial_move (d : Regime n p) (e : Start p) (i : ℕ) (w : Sample n p) :
    Move d i ((trial d e).state i w) ((trial d e).state (i+1) w) := by
  unfold Trial.state trial
  simp only [shifted_step]
  exact ⟨_,_,rfl⟩

theorem Good.raw_low (hg : Good d i s z) : 1/2 ≤ ‖raw d.K i s z‖ := by
  linarith [(abs_le.mp hg.1.1).1,d.rerr]

theorem Good.w (hg : Good d i s z) (hm : Move d i s z) :
    W z i = ‖raw d.K i s z‖⁻¹ • raw d.K i s z := by
  obtain ⟨x,y,rfl⟩ := hm
  rw [spike_w,normalize_eq (norm_pos_iff.mp (by linarith [hg.raw_low] :
    0 < ‖raw d.K i s (spikeDraw _ _ _ _ x y)‖))]

theorem raw_decomp (d : Regime n p) (i : ℕ) (s z : Hist n p) :
    raw d.K i s z = colNoise d.a d.K i s z + colShift d i s := by
  rw [colNoise,colShift,sub_add_cancel]

theorem Good.component (hg : Good d i s z) (hm : Move d i s z)
    (hs : Ready i s) (h : Active d i s) {u : E n} (hu : ‖u‖ ≤ 2*d.L)
    {b : ℝ} (hb : |⟪u,colNoise d.a d.K i s z⟫| ≤ b) :
    |⟪u,W z i⟫| ≤ d.G * (|align d.a i s| + b) := by
  have hl := d.Lpos
  have hshift : |⟪u,colShift d i s⟫| ≤ 2*d.L^3*|align d.a i s| := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [colShift,norm_smul,Real.norm_eq_abs,abs_mul]
    calc
      _ ≤ (2*d.L)*(d.L*|align d.a i s| * d.L) := by
        gcongr
        · exact d.left
        · exact h.fs hs
      _ = _ := by ring
  have hG : 2 ≤ d.G := by linarith [d.Lbig,d.LG]
  have hpos : 0 < ‖raw d.K i s z‖ := by linarith [hg.raw_low]
  rw [hg.w hm,real_inner_smul_right,abs_mul,abs_of_pos (inv_pos.mpr hpos)]
  have hi : ‖raw d.K i s z‖⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀ hpos]; linarith [hg.raw_low]
  refine (mul_le_mul_of_nonneg_right hi (abs_nonneg _)).trans ?_
  rw [raw_decomp,inner_add_right]
  have he := (abs_add_le _ _).trans (add_le_add hb hshift)
  nlinarith only [he,mul_le_mul_of_nonneg_right d.gamma (abs_nonneg (align d.a i s)),
    mul_le_mul_of_nonneg_right hG ((abs_nonneg _).trans hb)]

structure Controlled (d : Regime n p) (i : ℕ) (s z : Hist n p) : Prop where
  hit₁ : |hit d.a i z| ≤ d.G * (|align d.a i s| + d.ξ*d.r)
  hit₂ : |⟪d.K d.a.s,W z i⟫| ≤ d.G * (|align d.a i s| + d.ξ*d.r)
  op : ‖d.K (W z i)‖ ≤ d.G
  mixed : |⟪removed d.a i s,d.K (W z i)⟫| ≤
    d.G * (|align d.a i s| + |cross d.a d.K i s z|)

theorem Good.control (hg : Good d i s z) (hm : Move d i s z)
    (hs : Ready i s) (h : Active d i s) : Controlled d i s z := by
  have hl := d.Lpos
  refine ⟨hg.component hm hs h (by linarith [d.sSize]) hg.1.2.1,
    hg.component hm hs h (by linarith [d.act]) hg.1.2.2.1,?_,?_⟩
  · have hpos : 0 < ‖raw d.K i s z‖ := by linarith [hg.raw_low]
    have hi : ‖raw d.K i s z‖⁻¹ ≤ 2 := by
      rw [inv_le_iff_one_le_mul₀ hpos]; linarith [hg.raw_low]
    rw [hg.w hm,map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hpos)]
    refine (mul_le_mul_of_nonneg_right hi (norm_nonneg _)).trans ?_
    rw [raw_decomp,map_add]
    have he := (norm_add_le _ _).trans (add_le_add hg.1.2.2.2 (shift_op d hs h le_rfl))
    nlinarith only [he,d.Lbig,d.soft]
  · rw [cross,← sym_inner d.symm,← sym_inner d.symm]
    exact hg.component hm hs h h.krem le_rfl

theorem Controlled.hit_small (hc : Controlled d i s z) (h : Active d i s) :
    |hit d.a i z| ≤ 4*d.G*d.r := by
  refine hc.hit₁.trans ?_
  rw [mul_comm 4, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (by linarith [h.primary.1,mul_le_of_le_one_left d.rpos.le d.xsmall]) d.Gpos.le

theorem Good.bnorm (hg : Good d i s z) (hc : Controlled d i s z) (h : Active d i s) :
    |‖B z i‖-1| ≤ d.ε*d.r := hg.2.2 (hc.hit_small h)

theorem Good.q (hg : Good d i s z) (hm : Move d i s z) (hc : Controlled d i s z)
    (h : Active d i s) : Q z (i+1) = ‖B z i‖⁻¹ • B z i := by
  have hb : 0 < ‖B z i‖ := by linarith [(abs_le.mp (hg.bnorm hc h)).1,d.rerr]
  obtain ⟨x,y,rfl⟩ := hm
  rw [spike_q,normalize_eq (norm_pos_iff.mp hb)]

end GraphClustering.Probe
end
