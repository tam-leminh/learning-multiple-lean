module

public import ProbePath

/-! Closing the auxiliary stopping argument by telescoping the projected form. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real InnerProductSpace ContinuousLinearMap
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Probe

variable {n p i : ℕ}
variable {d : Regime n p} {S : ℕ → Hist n p}


theorem Along.missing (h : Along d S) (hi : i ≤ d.m) (x : E n) :
    ‖x - leftP i (S i) x‖^2 = ∑ k ∈ range i, ⟪x,W (S (k+1)) k⟫ ^ 2 := by
  have hh := sum_range_sub (fun j => ‖x-leftP j (S j) x‖^2) i
  have he : leftP 0 (S 0) x = x := cut_free (by intro k hk; omega)
  rw [he,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),sub_zero] at hh
  refine hh.symm.trans (sum_congr rfl fun j hj => ?_)
  exact (h.step j).energy (h.frames (j+1) ((mem_range.mp hj).trans_le hi)) x

theorem proj_adjust {x : E n} (s : Hist n p) (hu : ‖x-leftP i s x‖^2 ≤ allowance d)
    (hx : ‖d.K x‖ ≤ d.L/2) : ‖d.K (leftP i s x)‖ ≤ d.L := by
  have hg := d.Gpos
  have hd := d.Dpos
  have hr := d.rpos
  have hv : ‖x-leftP i s x‖ ≤ 2*d.G*√d.κ*√d.r := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt d.kpos.le, Real.sq_sqrt d.rpos.le]
    unfold allowance at hu
    linarith
  have hb : ‖d.K (x-leftP i s x)‖ ≤ d.L/2 := by
    refine (d.K.le_opNorm _).trans ((mul_le_mul d.op' hv (norm_nonneg _) (by positivity)).trans ?_)
    refine le_trans (le_of_eq ?_) d.kproj
    field_simp
  rw [map_sub] at hb
  have hh := norm_sub_le (d.K x) (d.K x - d.K (leftP i s x))
  rw [sub_sub_cancel] at hh
  linarith

theorem Along.projection (h : Along d S) (hi : i ≤ d.m) (hb : Below d i (S i))
    (ha : ∀ k < i, Active d k (S k)) :
    |projected d i (S i) - ⟪d.a.s,d.K d.a.s⟫| ≤ 20*d.G^3*(d.κ*d.r) := by
  obtain ⟨h₁,h₂,h₃⟩ := h.totals hi hb ha
  have hh := sum_range_sub (fun j => projected d j (S j)) i
  have he : projected d 0 (S 0) = ⟪d.a.s,d.K d.a.s⟫ := by
    have h₀ : leftP 0 (S 0) d.a.s = d.a.s := cut_free (by intro k hk; omega)
    rw [projected,h₀]
  rw [he] at hh
  rw [← hh]
  have hd (k) (hk : k ∈ range i) := (h.step k).change_le
    (h.frames (k+1) ((mem_range.mp hk).trans_le hi))
    (h.control ((mem_range.mp hk).trans_le hi) (ha k (mem_range.mp hk)))
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hd).trans ?_)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum]
  have hG := d.Gpos
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity)) h₂) h₃).trans ?_
  have hq := d.kpos
  have hr := d.rpos
  unfold allowance
  nlinarith only [mul_le_mul_of_nonneg_right d.Gone (show 0 ≤ d.G^2*d.κ*d.r by positivity)]

theorem Along.maintain (h : Along d S) (hi : i ≤ d.m) (hb : Below d i (S i))
    (ha : ∀ k < i, Active d k (S k)) : Active d i (S i) := by
  obtain ⟨h₁,h₂,_⟩ := h.totals hi hb ha
  refine ⟨hb,proj_adjust _ ?_ d.act,proj_adjust _ ?_ ?_,?_⟩
  · rw [h.missing hi]
    exact h₁
  · rw [h.missing hi]
    exact h₂
  · rw [← square_eval]
    exact d.act₂
  · have he : gain d.a d.K i (S i) - d.a.rate d.K =
        d.a.α^2 * (projected d i (S i) - ⟪d.a.s,d.K d.a.s⟫) := by
      rw [gain,Spike.rate,Spike.rate,projected,proj_form,mul_sub]
    refine (abs_sub_le _ (d.a.rate d.K) _).trans ?_
    rw [he,abs_mul,abs_of_nonneg (sq_nonneg _)]
    have hp := mul_le_mul d.alpha (h.projection hi hb ha) (abs_nonneg _) d.Lpos.le
    linarith only [hp,d.slope,mul_le_mul_of_nonneg_right d.kgain d.rpos.le]

theorem Along.active (h : Along d S) (hi : i < d.m) (hb : Before d S i) :
    Active d i (S i) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    exact h.maintain hi.le (hb i le_rfl) fun j hj =>
      ih j hj (hj.trans hi) fun k hk => hb k (hk.trans hj.le)

end GraphClustering.Probe
end
