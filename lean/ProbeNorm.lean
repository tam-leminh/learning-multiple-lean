module

public import ProbeTails

/-! Squared norm concentration for the shifted column and row products. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real InnerProductSpace ContinuousLinearMap
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Probe

variable {n p i : ℕ}
variable (d : Regime n p)
variable {k : ℕ}

theorem shift_square {U : Op k} (hU : Sym U) (b x : E k) :
    ‖U (gnoise x) + b‖^2 - 1 = centered (U^2) ((2:ℝ) • U b) x +
      (tr (U^2)/k - 1) + ‖b‖^2 := by
  rw [norm_add_sq_real,← real_inner_self_eq_norm_sq (U _),sym_inner hU,
    centered,square_eval,real_inner_smul_left,real_inner_comm (gnoise x),
    ← sym_inner hU (gnoise x) b]
  ring

theorem shifted_norm_tail (hk : (n:ℝ) ≤ d.L*k) (hk' : 0 < k)
    {U : Op k} (hU : Sym U) (ho : d.r * ‖U^2‖ ≤ d.D^2)
    (ht : tr (U^4) ≤ d.L*k) (ht' : |tr (U^2)/k - 1| ≤ d.ε*d.r/4)
    {b : E k} (hb : ‖b‖^2 ≤ d.ε*d.r/4) (hl : ‖(2:ℝ) • U b‖ ≤ 1) :
    stdGaussian (E k) {x | d.ε*d.r < |‖U (gnoise x)+b‖-1|} ≤ 2 * ex (failPower d) := by
  rw [fourth_sq] at ht
  refine (measure_mono ?_).trans (quad_tail d hk hk' (sym_square hU) ho ht hl)
  intro x hx
  change d.ε*d.r < |‖U (gnoise x)+b‖-1| at hx
  change d.ε*d.r/2 ≤ |centered _ _ x|
  have hx' : |‖U (gnoise x)+b‖-1| ≤ |‖U (gnoise x)+b‖^2-1| := by
    rw [show ‖U (gnoise x)+b‖^2-1 = (‖U (gnoise x)+b‖-1)*(‖U (gnoise x)+b‖+1) by ring,
      abs_mul]
    exact le_mul_of_one_le_right (abs_nonneg _) ((by linarith [norm_nonneg (U (gnoise x)+b)] :
      1 ≤ ‖U (gnoise x)+b‖+1).trans (le_abs_self _))
  rw [shift_square hU b x] at hx'
  have hh := (hx.trans_le hx').le
  exact le_of_not_gt fun h => by
    rcases le_abs.mp hh with h₁|h₁ <;>
      linarith [(abs_lt.mp h).1,(abs_lt.mp h).2,(abs_le.mp ht').1,(abs_le.mp ht').2,
        sq_nonneg ‖b‖]

theorem Regime.op' : ‖d.K‖ ≤ d.D/√d.r := by rw [← inv_div]; exact d.op

theorem Regime.norm_product {S T : Op n} (hS : ‖S‖ ≤ ‖d.K‖) (hT : ‖T‖ ≤ ‖d.K‖) :
    d.r * ‖S*T‖ ≤ d.D^2 := by
  have hr := d.rpos
  have hd := d.Dpos
  have hb := d.op'
  calc
    _ ≤ d.r * (‖S‖ * ‖T‖) := mul_le_mul_of_nonneg_left (norm_mul_le _ _) hr.le
    _ ≤ d.r * ((d.D/√d.r) * (d.D/√d.r)) := by gcongr <;> exact le_trans (by assumption) hb
    _ = _ := by rw [← sq,div_pow,Real.sq_sqrt hr.le]; field_simp

variable {s : Hist n p}

theorem Regime.LG : d.L ≤ d.G := by
  have hh : d.L ≤ d.L^3 := le_self_pow₀ d.Lone (by decide)
  linarith [d.gamma,d.Lpos]

theorem Regime.soft : 3*d.L^2 ≤ d.G := by
  have hh : d.L^2 ≤ d.L^3 := pow_le_pow_right₀ d.Lone (by decide)
  linarith [d.gamma,sq_nonneg d.L]

theorem Regime.mean_sq {x : E k} (h : ‖x‖ ≤ 4*d.L*d.G*d.r) :
    ‖x‖^2 ≤ d.ε*d.r/4 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  nlinarith only [mul_le_mul_of_nonneg_right d.rmean d.rpos.le]

theorem Regime.mean_small {x : E k} (h : ‖x‖ ≤ 4*d.L*d.G*d.r) :
    ‖x‖ ≤ 1/2 := by nlinarith [d.mean_sq h,d.rerr]

def colShift (i : ℕ) (s : Hist n p) :=
  (d.a.left*align d.a i s) • compK d.K i s d.a.s

theorem colShift_bound (hs : Ready i s) (h : Active d i s) :
    ‖colShift d i s‖ ≤ 3*d.L^2*d.r := by
  have hl := d.Lpos
  have hr := d.rpos
  rw [colShift,norm_smul,Real.norm_eq_abs,abs_mul]
  calc
    _ ≤ d.L*(3*d.r)*d.L := by gcongr; exact d.left; exact h.primary.1; exact h.fs hs
    _ = _ := by ring

theorem shift_op (hs : Ready i s) (h : Active d i s) {U : Op n} (hu : ‖U‖ ≤ ‖d.K‖) :
    ‖U (colShift d i s)‖ ≤ 1/2 := by
  have hl := d.Lpos
  have hr := d.rpos
  have hd := d.Dpos
  calc
    _ ≤ ‖U‖ * ‖colShift d i s‖ := U.le_opNorm _
    _ ≤ (d.D/√d.r)*(3*d.L^2*d.r) :=
      mul_le_mul (hu.trans d.op') (colShift_bound d hs h) (norm_nonneg _) (by positivity)
    _ = (6*d.L^2*d.D*√d.r)/2 := by field_simp; rw [Real.sq_sqrt hr.le]; ring
    _ ≤ _ := by linarith [d.rshift]

theorem column_norm_tail (hi : i < d.m) (hs : Ready i s) (h : Active d i s) :
    stdGaussian (E n) {x |
      d.ε*d.r < |‖compK d.K i s (gnoise x) + colShift d i s‖-1|} ≤
      2 * ex (failPower d) := by
  have ho : ‖compK d.K i s‖ ≤ ‖d.K‖ := hs.1.squeeze_op _
  have hu : d.r * ‖compK d.K i s ^ 2‖ ≤ d.D^2 := by rw [sq]; exact d.norm_product ho ho
  refine shifted_norm_tail d d.self_aspect d.npos (U := compK d.K i s) (squeeze_sym d.symm i (W s)) hu
    ((hs.1.squeeze_fourth d.symm).1.trans d.fourth) (d.trace i hi _ hs.1)
    (d.mean_sq ((colShift_bound d hs h).trans ?_)) ?_
  · have he := mul_le_mul_of_nonneg_right d.LG d.Lpos.le
    exact mul_le_mul_of_nonneg_right (by nlinarith) d.rpos.le
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith [shift_op d hs h ho]

theorem right_sq (hs : Ready i s) : (rightP i s)^2 = rightP i s := by
  ext1 x
  rw [square_eval]
  exact hs.2.proj _

theorem Regime.msmall : (d.m:ℝ) ≤ n*d.r^2 := by
  have he : d.κ ≤ 1 := by linarith [d.ksmall,d.esmall]
  have hl : 1 ≤ 32*d.L^2*d.D^2 := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ d.Lone)) (one_le_pow₀ d.Dbig)
  refine (le_mul_of_one_le_left (by positivity) hl).trans (d.horizon.trans ?_)
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (by positivity) he) (sq_nonneg _)

theorem Regime.row_amount (hi : i < d.m) : (↑(i+1 : ℕ):ℝ)/p ≤ d.ε*d.r/4 := by
  have hp : (0:ℝ) < p := by exact_mod_cast d.ppos
  have hl := d.Lpos
  have hr := d.rpos
  have h₁ : d.L ≤ d.L^2 := le_self_pow₀ d.Lone (by decide)
  have h₂ : d.L^2 ≤ d.L^2*d.G^2 := le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ d.Gone)
  have hh : d.L*d.r ≤ d.ε/4 := by
    nlinarith [mul_le_mul_of_nonneg_right (h₁.trans h₂) hr.le,d.rmean]
  rw [div_le_iff₀ hp]
  have hle : (↑(i+1 : ℕ):ℝ) ≤ d.m := by exact_mod_cast hi
  refine hle.trans (d.msmall.trans ?_)
  nlinarith only [mul_le_mul_of_nonneg_right d.aspect (sq_nonneg d.r),
    mul_le_mul_of_nonneg_right hh (mul_nonneg hr.le hp.le)]

def rowShift (i : ℕ) (s : Hist n p) (u : ℝ) := (d.a.right*u) • rightP i s d.a.t

theorem row_norm_tail (hi : i < d.m) (hs : Ready i s)
    {u : ℝ} (hu : |u| ≤ 4*d.G*d.r) :
    stdGaussian (E p) {y |
      d.ε*d.r < |‖rightP i s (gnoise y) + rowShift d i s u‖-1|} ≤
      2 * ex (failPower d) := by
  have hp : (0:ℝ) < p := by exact_mod_cast d.ppos
  have hL := d.Lpos
  have hG := d.Gpos
  have hr := d.rpos
  have hb : ‖rowShift d i s u‖ ≤ 4*d.L*d.G*d.r := by
    rw [rowShift,norm_smul,Real.norm_eq_abs,abs_mul]
    have he : ‖rightP i s d.a.t‖ ≤ 1 := (hs.2.contract _).trans_eq d.unit
    calc
      _ ≤ d.L*(4*d.G*d.r)*1 := by gcongr; exact d.right
      _ = _ := by ring
  refine shifted_norm_tail d d.aspect d.ppos (U := rightP i s) (cut_sym _ _) ?_ ?_ ?_
    (d.mean_sq hb) ?_
  · rw [right_sq hs]
    exact ((mul_le_of_le_one_left (norm_nonneg _) d.rsmall).trans hs.2.op).trans (one_le_pow₀ d.Dbig)
  · rw [fourth_sq,right_sq hs,right_sq hs,rightP,hs.2.tr_cut,Fintype.card_fin]
    exact (sub_le_self _ (by positivity)).trans (le_mul_of_one_le_left hp.le d.Lone)
  · rw [right_sq hs,rightP,hs.2.tr_cut,Fintype.card_fin,sub_div,div_self hp.ne',
      sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_nonneg (by positivity)]
    exact d.row_amount hi
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have h : ‖rightP i s (rowShift d i s u)‖ ≤ 1/2 := (hs.2.contract _).trans (d.mean_small hb)
    linarith

end GraphClustering.Probe
end
