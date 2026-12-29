module

public import ProbeHistory

/-! Elementary spectral calculations for the symmetric matrices in the recursion. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real InnerProductSpace ContinuousLinearMap
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Probe

variable {n p i : ℕ}

variable {T : Op n} {b : OrthonormalBasis (Fin n) ℝ (E n)} {v : Fin n → ℝ}

abbrev Sym (T : Op n) : Prop := T.toLinearMap.IsSymmetric
def Diagonal (T : Op n) (b : OrthonormalBasis (Fin n) ℝ (E n)) (v : Fin n → ℝ) :=
  ∀ k, T (b k) = v k • b k

theorem diagonalize (hT : Sym T) : ∃ b v, Diagonal T b v := by
  have hn : Module.finrank ℝ (E n) = n := by rw [finrank_euclideanSpace,Fintype.card_fin]
  exact ⟨hT.eigenvectorBasis hn,hT.eigenvalues hn,hT.apply_eigenvectorBasis hn⟩

theorem Diagonal.bound (h : Diagonal T b v) (k : Fin n) : |v k| ≤ ‖T‖ := by
  have hm := T.le_opNorm (b k)
  rwa [h,norm_smul,Real.norm_eq_abs,b.orthonormal.norm_eq_one,mul_one,mul_one] at hm

theorem Diagonal.trace (h : Diagonal T b v) : tr T = ∑ k, v k := by
  refine (LinearMap.trace_eq_sum_inner T.toLinearMap b).trans ?_
  refine sum_congr rfl fun k _ => ?_
  change ⟪b k,T (b k)⟫ = _
  rw [h, real_inner_smul_right,real_inner_self_eq_norm_sq,b.orthonormal.norm_eq_one,
    one_pow,mul_one]

theorem Diagonal.pow (h : Diagonal T b v) (d : ℕ) :
    Diagonal (T^d) b (fun k => v k ^ d) := by
  intro k
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ']
    change T ((T^d) (b k)) = v k ^ (d+1) • b k
    rw [ih, map_smul,h,smul_smul,pow_succ]

theorem Diagonal.sum (h : Diagonal T b v) (x : Fin n → ℝ) :
    T (∑ k, x k • b k) = ∑ k, (x k * v k) • b k := by
  simp only [map_sum,map_smul,show ∀ k, T (b k) = v k • b k from h,smul_smul]

theorem basis_pair (b : OrthonormalBasis (Fin n) ℝ (E n)) (x y : Fin n → ℝ) :
    ⟪∑ k, x k • b k, ∑ k, y k • b k⟫ = ∑ k, x k * y k := by
  rw [sum_inner]
  refine sum_congr rfl fun k _ => ?_
  rw [real_inner_smul_left,inner_sum,sum_eq_single_of_mem k (mem_univ _)]
  · rw [real_inner_smul_right,real_inner_self_eq_norm_sq,b.orthonormal.norm_eq_one,
      one_pow,mul_one]
  · intro j _ hjk
    rw [real_inner_smul_right,b.orthonormal.inner_eq_zero hjk.symm,mul_zero]

theorem basis_energy (b : OrthonormalBasis (Fin n) ℝ (E n)) (x : E n) :
    ∑ k, ⟪b k,x⟫ ^ 2 = ‖x‖ ^ 2 := by
  simpa only [Real.norm_eq_abs,sq_abs] using b.sum_sq_norm_inner_right x

theorem Diagonal.form (h : Diagonal T b v) (x : E n) :
    ⟪x,T x⟫ = ∑ i, v i * ⟪b i,x⟫^2 := by
  conv_lhs => rw [← b.sum_repr x,h.sum,basis_pair]
  refine sum_congr rfl fun i _ => ?_
  rw [b.repr_apply_apply]
  ring

theorem Diagonal.norm_sq (h : Diagonal T b v) (x : E n) :
    ‖T x‖^2 = ∑ i, (v i)^2 * ⟪b i,x⟫^2 := by
  conv_lhs => rw [← b.sum_repr x,h.sum,← real_inner_self_eq_norm_sq,basis_pair]
  refine sum_congr rfl fun i _ => ?_
  rw [b.repr_apply_apply]
  ring

theorem Diagonal.opBound (h : Diagonal T b v) {u : ℝ} (hu : 0 ≤ u) (hv : ∀ k, |v k| ≤ u) :
    ‖T‖ ≤ u := by
  refine T.opNorm_le_bound hu fun x => ?_
  apply le_of_sq_le_sq _ (by positivity : 0 ≤ u * ‖x‖)
  rw [h.norm_sq,mul_pow,← basis_energy b x,mul_sum]
  refine sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact sq_le_sq.mpr ((hv k).trans (le_abs_self _))

theorem Diagonal.sym (h : Diagonal T b v) : Sym T := by
  intro x y
  change ⟪T x,y⟫ = ⟪x,T y⟫
  rw [← b.sum_repr x,← b.sum_repr y,h.sum,h.sum,basis_pair,basis_pair]
  exact sum_congr rfl fun i _ => by ring

end GraphClustering.Probe
end
