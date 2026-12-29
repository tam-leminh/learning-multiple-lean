module

public import ProbeTune

/-! Deriving the working trace and signal bounds from (89). -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real InnerProductSpace ContinuousLinearMap
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Probe

variable {n p i : ℕ}
variable {b θ r ξ : ℝ} {m : ℕ}
variable {c : Tuning b θ} {a : Spike n p} {H : Op n}
variable (h : Inputs a H b c.ω r) (u : Scale c n m r ξ)


include h in
theorem input_bounds :
    ‖a.s‖ ≤ b ∧ ‖(H^2) a.s‖ ≤ b ∧ tr (H^4) ≤ b*n ∧ |a.α| ≤ b := by
  have hn : (0:ℝ) < n := by exact_mod_cast h.hn
  have ht : 0 ≤ tr (H^4) := by
    rw [fourth_sq]
    exact tr_square_nonneg (sym_square h.symm)
  have hb : 0 < b := by linarith [c.big]
  have ha : 0 < a.α := (inv_pos.mpr hb).trans_le h.alpha.1
  have ht' := div_nonneg ht hn.le
  exact ⟨by linarith [h.size,norm_nonneg ((H^2) a.s)],
    by linarith [h.size,norm_nonneg a.s],
    (div_le_iff₀ hn).mp (by linarith [h.size,norm_nonneg a.s,norm_nonneg ((H^2) a.s)]),
    by rw [abs_of_pos ha]; exact h.alpha.2⟩

include h u in
theorem clip_slope : |a.rate (clip r c.D H) - a.rate H| ≤ c.ε*r/2 := by
  obtain ⟨_,hh,_,ha⟩ := input_bounds h
  have hb : 0 < b := by linarith [c.big]
  have hr := u.rpos
  rw [Spike.rate,Spike.rate,← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _),abs_sub_comm]
  have hF := (clip_bounds h.symm hr c.dpos).form a.s
  have he : (√r/c.D) ≤ √r := div_le_self (by positivity) c.Dbig
  calc
    _ ≤ b^2 * ((√r)^3 * b^2) := by
      apply mul_le_mul (sq_le_sq.mpr (ha.trans (le_abs_self _))) (hF.trans ?_) (abs_nonneg _)
        (by positivity)
      have hd := c.dpos
      gcongr
    _ = b^4*√r*r := by
      rw [pow_succ (√r) 2,Real.sq_sqrt hr.le]; ring
    _ ≤ _ := by
      have hx : b^4*√r ≤ c.ε/2 := le_trans (by gcongr; exact u.rle) c.rclip
      linarith [mul_le_mul_of_nonneg_right hx hr.le]

include h u in
theorem trace_clip :
    |tr ((clip r c.D H)^2)/n - 1| ≤ c.ε*r/8 := by
  let K := clip r c.D H
  have hn : (0:ℝ) < n := by exact_mod_cast h.hn
  have hr := u.rpos
  have hc := clip_bounds h.symm hr c.dpos
  have hl := hc.loss.trans (mul_le_mul_of_nonneg_left (input_bounds h).2.2.1
    (show 0 ≤ 2*(√r/c.D)^2 by positivity))
  rw [div_pow,Real.sq_sqrt hr.le] at hl
  have he : (tr (H^2) - tr (K^2))/n ≤ c.ε*r/16 := by
    rw [div_le_iff₀ hn]
    refine hl.trans ?_
    calc
      _ = (2*b/c.D^2) * (r*n) := by ring
      _ ≤ c.ε/16 * (r*n) := mul_le_mul_of_nonneg_right c.traceLoss (by positivity)
      _ = _ := by ring
  rw [sub_div] at he
  have h' : tr (K^2)/n ≤ tr (H^2)/n := div_le_div_of_nonneg_right hc.second hn.le
  obtain ⟨ha,hb⟩ := abs_le.mp h.second
  change |tr (K^2)/n - 1| ≤ _
  rw [abs_le]
  constructor <;> linarith [mul_le_mul_of_nonneg_right c.osmall hr.le,
    mul_pos c.epos hr]

include h u in
theorem trace_after (hi : i < m) {w : ℕ → E n} (hw : Frame i w) :
    |tr (squeeze (clip r c.D H) i w ^ 2)/n - 1| ≤ c.ε*r/4 := by
  let K := clip r c.D H
  have hc := clip_bounds h.symm u.rpos c.dpos
  have hn : (0:ℝ) < n := by exact_mod_cast h.hn
  have hr := u.rpos
  have hd := c.dpos
  have hk : ‖K‖^2 ≤ c.D^2/r := by
    have ho := hc.op
    rw [inv_div] at ho
    refine (pow_le_pow_left₀ (norm_nonneg _) ho 2).trans_eq ?_
    rw [div_pow,Real.sq_sqrt hr.le]
  obtain ⟨ha,hb⟩ := hw.squeeze_tr hc.symm
  have hl : (tr (K^2)-tr (squeeze K i w ^ 2))/n ≤ c.ε*r/8 := by
    rw [div_le_iff₀ hn]
    have him : (i:ℝ) ≤ m := by exact_mod_cast hi.le
    have he : 16*c.D^2*m ≤ c.ε*n*r^2 := by
      refine le_trans ?_ (u.restrict.trans ?_)
      · have h₁ := one_le_pow₀ (n := 2) c.cone
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (by linarith) (sq_nonneg _)) (by positivity)
      · gcongr; exact c.ksmall
    refine hb.trans (le_trans (b := 2*(m:ℝ)*(c.D^2/r)) ?_ ?_)
    · change 2*(i:ℝ)*‖K‖^2 ≤ _
      gcongr
    · field_simp
      linarith
  rw [sub_div] at hl
  have hu : tr (squeeze K i w ^ 2)/n ≤ tr (K^2)/n := div_le_div_of_nonneg_right ha hn.le
  have ht : |tr (K^2)/n - 1| ≤ c.ε*r/8 := trace_clip h u
  change |tr (squeeze K i w ^ 2)/n - 1| ≤ _
  rw [abs_le] at ht ⊢
  constructor <;> linarith [mul_pos c.epos hr]

/-- The only input beyond (89) is the scale range and the two dimensions. -/
def regime : Regime n p where
  a := a
  K := clip r c.D H
  σ := a.rate H
  L := cap b
  G := guardSize b
  D := c.D
  ε := c.ε
  κ := c.κ
  r := r
  ξ := ξ
  m := m
  mn := u.mn
  nbig := (u.small h.toSide).1
  pbig := (u.small h.toSide).2
  aspect := h.aspect.trans (mul_le_mul_of_nonneg_right (by linarith [c.bounds.1,c.cpos]) (by positivity))
  reverse := h.reverse.trans (mul_le_mul_of_nonneg_right (by linarith [c.bounds.1,c.cpos]) (by positivity))
  unit := h.unit
  sig := h.rate
  Lbig := c.clarge
  Gbig := le_rfl
  Dbig := c.Dbig
  epos := c.epos
  esmall := c.esmall
  kpos := c.kpos
  ksmall := c.ksmall
  kproj := c.kproj
  kgain := c.kgain
  rpos := u.rpos
  rsmall := u.rle.trans c.rsmall
  rscale := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right u.rle c.dpos.le)
    c.cpos.le).trans c.rscale
  rshift := (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt u.rle)
    (mul_nonneg (by positivity) c.dpos.le)).trans c.rshift
  rmean := (mul_le_mul_of_nonneg_left u.rle (by positivity)).trans c.rmean
  xpos := u.xpos
  xsmall := u.xle
  horizon := u.restrict
  total := u.total
  sSize := (input_bounds h).1.trans c.bounds.1
  left := (left_le a h.hn (by linarith [c.big]) (input_bounds h).2.2.2 h.reverse).trans c.bounds.2
  right := (right_le a h.hp (by linarith [c.big]) (input_bounds h).2.2.2 h.aspect).trans c.bounds.2
  alpha := (sq_le_sq.mpr ((input_bounds h).2.2.2.trans (le_abs_self _))).trans c.bounds.2
  symm := (clip_bounds h.symm u.rpos c.dpos).symm
  op := (clip_bounds h.symm u.rpos c.dpos).op
  slope := clip_slope h u
  act := by
    obtain ⟨h₁,h₂,_⟩ := input_bounds h
    have hb : 2*b ≤ cap b/2 := by unfold cap; nlinarith [c.big]
    refine le_trans (b := 2*b) ?_ hb
    apply le_of_sq_le_sq _ (by linarith [c.big])
    refine ((clip_bounds h.symm u.rpos c.dpos).act a.s).trans ?_
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) h₁ 2,pow_le_pow_left₀ (norm_nonneg _) h₂ 2]
  act₂ := ((clip_bounds h.symm u.rpos c.dpos).act₂ a.s).trans
    ((input_bounds h).2.1.trans c.bounds.1)
  fourth := (clip_bounds h.symm u.rpos c.dpos).fourth.trans
    ((input_bounds h).2.2.1.trans (mul_le_mul_of_nonneg_right (by linarith [c.bounds.1,c.cpos])
      (by positivity)))
  second := (clip_bounds h.symm u.rpos c.dpos).second.trans
    (second_upper h.hn h.second (c.omega u.rle))
  trace := fun _ hi _ hw => trace_after h u hi hw

end GraphClustering.Probe
end
