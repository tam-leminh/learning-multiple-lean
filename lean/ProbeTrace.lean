module

public import ProbeClip

/-! Trace estimates for projections of symmetric matrices. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real InnerProductSpace ContinuousLinearMap
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Probe

variable {n p i : ℕ}


theorem tr_mul_comm (U V : Op n) : tr (U*V) = tr (V*U) :=
  LinearMap.trace_mul_comm ℝ U.toLinearMap V.toLinearMap

theorem adj_mul (U V : Op n) : adjoint (U*V) = adjoint V * adjoint U :=
  adjoint_comp U V

theorem tr_basis (U : Op n) (b : OrthonormalBasis (Fin n) ℝ (E n)) :
    tr U = ∑ j, ⟪b j,U (b j)⟫ := LinearMap.trace_eq_sum_inner U.toLinearMap b

theorem tr_gram (U : Op n) (b : OrthonormalBasis (Fin n) ℝ (E n)) :
    tr (adjoint U * U) = ∑ j, ‖U (b j)‖^2 := by
  rw [tr_basis _ b]
  simp only [mul_eval,adjoint_inner_right,real_inner_self_eq_norm_sq]

theorem tr_sq {U : Op n} (hU : Sym U) (b : OrthonormalBasis (Fin n) ℝ (E n)) :
    tr (U^2) = ∑ j, ‖U (b j)‖^2 := by
  simpa only [sym_adjoint hU, sq] using tr_gram U b

theorem tr_square_nonneg {U : Op n} (hU : Sym U) : 0 ≤ tr (U^2) := by
  rw [tr_sq hU (EuclideanSpace.basisFun _ _)]
  exact sum_nonneg fun _ _ => sq_nonneg _

theorem mixed_fourth {U V : Op n} (hU : Sym U) (hV : Sym V) :
    2*tr (adjoint (U*V) * (U*V)) ≤ tr (U^4) + tr (V^4) := by
  have h : Sym (U^2 - V^2) := by
    intro x y
    change ⟪(U^2-V^2) x,y⟫ = ⟪x,(U^2-V^2) y⟫
    rw [sub_apply,sub_apply,inner_sub_left,inner_sub_right,sym_inner (sym_square hU),
      sym_inner (sym_square hV)]
  have hp := tr_square_nonneg h
  rw [sq,sub_mul,mul_sub,mul_sub,map_sub,map_sub,map_sub,tr_mul_comm (V^2) (U^2)] at hp
  rw [fourth_sq,fourth_sq,sq (U^2),sq (V^2),adj_mul,sym_adjoint hU,sym_adjoint hV,
    mul_assoc,tr_mul_comm V,← mul_assoc,← sq U, mul_assoc (U^2) V V,← sq V]
  linarith

variable {w : ℕ → E n}

theorem cut_sym (i : ℕ) (w : ℕ → E n) : Sym (cut i w) := cut_symm i w

theorem Frame.op (hw : Frame i w) : ‖cut i w‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one (fun x => by simpa only [one_mul] using hw.contract x)

theorem Frame.loss (hw : Frame i w) (U : Op n) :
    tr (adjoint U * U) - tr (adjoint (cut i w*U) * (cut i w*U)) =
      ∑ k ∈ range i, ‖adjoint U (w k)‖^2 := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  rw [tr_gram _ b,tr_gram _ b,← sum_sub_distrib]
  simp only [mul_eval, hw.energy, sub_sub_cancel]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [← basis_energy b]
  refine sum_congr rfl fun j _ => ?_
  rw [adjoint_inner_right,real_inner_comm]

theorem Frame.trace_bound (hw : Frame i w) (U : Op n) :
    0 ≤ tr (adjoint U * U) - tr (adjoint (cut i w*U) * (cut i w*U)) ∧
    tr (adjoint U * U) - tr (adjoint (cut i w*U) * (cut i w*U)) ≤ (i:ℝ)*‖U‖^2 := by
  rw [hw.loss U]
  refine ⟨sum_nonneg fun _ _ => sq_nonneg _,?_⟩
  calc
    _ ≤ ∑ _ ∈ range i, ‖U‖^2 := by
      refine sum_le_sum fun k hk => pow_le_pow_left₀ (norm_nonneg _) ?_ _
      simpa only [adjoint.norm_map,hw.unit _ (mem_range.mp hk),mul_one] using
        (adjoint U).le_opNorm (w k)
    _ = _ := by simp

def squeeze (K : Op n) (i : ℕ) (w : ℕ → E n) : Op n := cut i w * (K * cut i w)

theorem squeeze_eval (K : Op n) (i : ℕ) (w : ℕ → E n) (x : E n) :
    squeeze K i w x = cut i w (K (cut i w x)) := rfl

theorem squeeze_sym {K : Op n} (hK : Sym K) (i : ℕ) (w : ℕ → E n) : Sym (squeeze K i w) := by
  intro x y
  change ⟪squeeze K i w x,y⟫ = ⟪x,squeeze K i w y⟫
  rw [squeeze_eval,squeeze_eval,cut_symm,sym_inner hK,cut_symm]

theorem Frame.squeeze_op (hw : Frame i w) (K : Op n) : ‖squeeze K i w‖ ≤ ‖K‖ := by
  refine opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  exact (hw.contract _).trans ((K.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (hw.contract x) (norm_nonneg _)))

theorem Frame.squeeze_tr (hw : Frame i w) {K : Op n} (hK : Sym K) :
    tr ((squeeze K i w)^2) ≤ tr (K^2) ∧
      tr (K^2) - tr ((squeeze K i w)^2) ≤ 2*i*‖K‖^2 := by
  have hp := hw.trace_bound K
  have hq := hw.trace_bound (K * cut i w)
  have hs := squeeze_sym hK i w
  have he : tr (adjoint (cut i w*K) * (cut i w*K)) =
      tr (adjoint (K * cut i w) * (K * cut i w)) := by
    rw [adj_mul,adj_mul,sym_adjoint (cut_sym _ _),sym_adjoint hK,tr_mul_comm]
  have hl : (i:ℝ)*‖K*cut i w‖^2 ≤ i*‖K‖^2 := by
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ _) (by positivity)
    exact (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hw.op)
  rw [he,sym_adjoint hK,← sq K] at hp
  rw [show cut i w * (K * cut i w) = squeeze K i w from rfl,
    sym_adjoint hs,← sq (squeeze K i w)] at hq
  constructor <;> linarith

theorem Frame.squeeze_fourth (hw : Frame i w) {K : Op n} (hK : Sym K) :
    tr ((squeeze K i w)^4) ≤ tr (K^4) ∧
      tr (adjoint (K*squeeze K i w) * (K*squeeze K i w)) ≤ tr (K^4) := by
  let F := squeeze K i w
  have hs := squeeze_sym hK i w
  have ht : tr (F^4) ≤ tr (adjoint (K*F) * (K*F)) := by
    let b := EuclideanSpace.basisFun (Fin n) ℝ
    rw [fourth_sq,tr_sq (sym_square hs) b,tr_gram _ b]
    refine sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) ?_ _
    rw [square_eval,mul_eval]
    have hh : cut i w (F (b j)) = F (b j) := hw.proj _
    rw [squeeze_eval,hh]
    exact hw.contract _
  have hm := mixed_fourth hK hs
  unfold F at ht
  constructor <;> linarith

end GraphClustering.Probe
end
