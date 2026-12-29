module

public import ProbeControl

/-! One step removes a rank-one projection. The scalar energy lost over
the steps controls the signal drift without a uniform operator bound. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real InnerProductSpace ContinuousLinearMap
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Probe

variable {n p i : ℕ}
variable {d : Regime n p} {s z : Hist n p}


theorem Move.append (hm : Move d i s z) :
    W z = Function.update (W s) i (W z i) ∧
    Q z = Function.update (Q s) (i+1) (Q z (i+1)) := by
  obtain ⟨x,y,rfl⟩ := hm
  simp only [spikeDraw,draw,row,column,W,Q,Function.update_self,and_self]

theorem Move.reduce (hm : Move d i s z) (x : E n) :
    leftP (i+1) z x = leftP i s x - ⟪x,W z i⟫ • W z i := by
  have he : ∀ k < i, W z k = W s k :=
    fun k hk => by rw [hm.append.1,Function.update_of_ne hk.ne]
  rw [leftP,leftP,cut_apply,cut_apply,sum_range_succ,← sub_sub,
    real_inner_comm (W z i) x]
  congr 2
  exact sum_congr rfl fun k hk => by rw [he k (mem_range.mp hk)]

theorem Move.energy (hm : Move d i s z) (hz : Ready (i+1) z) (x : E n) :
    ‖x - leftP (i+1) z x‖^2 - ‖x - leftP i s x‖^2 = ⟪x,W z i⟫^2 := by
  have hh : W z i ∈ free i (W s) := by
    intro k hk
    have he := hz.1.last k hk
    have hw : W z k = W s k := by rw [hm.append.1,Function.update_of_ne hk.ne]
    rwa [hw] at he
  have hzero : ⟪x - leftP i s x,W z i⟫ = 0 := by
    rw [inner_sub_left,leftP,cut_symm,cut_free hh,sub_self]
  rw [hm.reduce x, sub_sub_eq_add_sub,add_sub_right_comm,norm_add_sq_real,
    real_inner_smul_right,hzero,norm_smul,hz.1.unit i (Nat.lt_succ_self i),
    Real.norm_eq_abs,mul_one,sq_abs]
  ring

def projected (d : Regime n p) (i : ℕ) (s : Hist n p) :=
  ⟪leftP i s d.a.s,d.K (leftP i s d.a.s)⟫

theorem Move.difference (hm : Move d i s z) :
    projected d (i+1) z - projected d i s =
      -2 * hit d.a i z * (⟪d.K d.a.s,W z i⟫ - ⟪removed d.a i s,d.K (W z i)⟫) +
      (hit d.a i z)^2 * ⟪W z i,d.K (W z i)⟫ := by
  have he : ⟪W z i,d.K (leftP i s d.a.s)⟫ =
      ⟪d.K d.a.s,W z i⟫ - ⟪removed d.a i s,d.K (W z i)⟫ := by
    rw [removed,inner_sub_left,sym_inner d.symm,sub_sub_cancel,← sym_inner d.symm,real_inner_comm]
  rw [projected,projected,hm.reduce]
  simp only [map_sub,map_smul,inner_sub_left,inner_sub_right,real_inner_smul_left,
    real_inner_smul_right]
  rw [← sym_inner d.symm (leftP i s d.a.s) (W z i), real_inner_comm (W z i) (d.K (leftP i s d.a.s)),he,hit]
  ring

theorem Move.change_le (hm : Move d i s z) (hz : Ready (i+1) z) (hc : Controlled d i s z) :
    |projected d (i+1) z - projected d i s| ≤
      (2+d.G)*(hit d.a i z)^2 + ⟪d.K d.a.s,W z i⟫^2 + ⟪removed d.a i s,d.K (W z i)⟫^2 := by
  have he : |⟪W z i,d.K (W z i)⟫| ≤ d.G := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [hz.1.unit i (Nat.lt_succ_self i),one_mul]
    exact hc.op
  have hq := mul_le_mul_of_nonneg_left he (sq_nonneg (hit d.a i z))
  have hq' := (show |(hit d.a i z)^2 * ⟪W z i,d.K (W z i)⟫| ≤ (hit d.a i z)^2 * d.G by
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]; exact hq)
  rw [hm.difference]
  refine (abs_add_le _ _).trans ((add_le_add le_rfl hq').trans ?_)
  generalize hit d.a i z = a
  generalize ⟪d.K d.a.s,W z i⟫ = b
  generalize ⟪removed d.a i s,d.K (W z i)⟫ = c
  rw [← le_sub_iff_add_le,abs_le]
  constructor <;> nlinarith [sq_nonneg (a-b),sq_nonneg (a+b),sq_nonneg (a-c),sq_nonneg (a+c)]

end GraphClustering.Probe
end
