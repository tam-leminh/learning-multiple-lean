module

public import SpikeRecovery

/-! Measurability of the spectral weight for a random symmetric operator. The proof compares two unrelated eigenbases, so no measurable eigenbasis choice is required. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real InnerProductSpace ContinuousLinearMap
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
open GraphClustering.Probe
namespace GraphClustering.Spike

variable {n p : ℕ}


variable {K H : Op n} {s : ℝ}

theorem sym_measurable (n : ℕ) : MeasurableSet {K : Op n | Probe.Sym K} := by
  have he : {K : Op n | Probe.Sym K} = {K | adjoint K = K} := by
    ext K
    change Probe.Sym K ↔ adjoint K = K
    refine ⟨sym_adjoint,fun h x y => ?_⟩
    change ⟪K x,y⟫ = ⟪x,K y⟫
    exact (congrArg (fun S : Op n => ⟪S x,y⟫) h).symm.trans (adjoint_inner_left K y x)
  rw [he]
  exact (isClosed_eq adjoint.continuous continuous_id).measurableSet

theorem coordinate_norm_le (b c : OrthonormalBasis (Fin n) ℝ (E n)) (D : Op n)
    {M : ℝ} (hM : 0 ≤ M) (h : ∀ i j, ⟪b i,D (c j)⟫^2 ≤ M) :
    ‖D‖ ≤ √(n*(n*M)) := by
  have hrow (i) : ‖adjoint D (b i)‖^2 ≤ n*M := by
    rw [← basis_energy c]
    have he (j) : ⟪c j,adjoint D (b i)⟫^2 ≤ M := by
      rw [adjoint_inner_right,real_inner_comm]
      exact h i j
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
      sum_le_sum (s := univ) (fun j _ => he j)
  apply opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro x
  apply le_of_sq_le_sq _ (by positivity)
  rw [← basis_energy b,mul_pow,Real.sq_sqrt (by positivity)]
  calc
    _ ≤ ∑ _ : Fin n, n*M*‖x‖^2 := by
      refine sum_le_sum fun i _ => ?_
      rw [← adjoint_inner_left]
      refine le_trans (sq_le_sq.mpr ((abs_real_inner_le_norm _ _).trans (le_abs_self _))) ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (hrow i) (sq_nonneg _)
    _ = _ := by simp [mul_assoc]

theorem coordinate_diff {b c : OrthonormalBasis (Fin n) ℝ (E n)} {v u : Fin n → ℝ}
    (hK : Diagonal K b v) (hH : Diagonal H c u) (i j : Fin n) :
    ⟪b i,(K-H) (c j)⟫ = (v i-u j)*⟪b i,c j⟫ := by
  rw [sub_apply,inner_sub_right,← sym_inner hK.sym,hK,hH,real_inner_smul_left,
    real_inner_smul_right,sub_mul]

theorem root_sq_sub {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (√x-√y)^2 ≤ |x-y| := by
  rcases le_total x y with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    nlinarith only [mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg x),
      Real.sq_sqrt hx, Real.sq_sqrt hy]
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    nlinarith only [mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg y),
      Real.sq_sqrt hx, Real.sq_sqrt hy]

theorem root_difference (hs : 0 ≤ s) (x y : ℝ) :
    (√(max x 0/(1+s*max x 0)) - √(max y 0/(1+s*max y 0)))^2 ≤ |x-y| := by
  have hx : 0 ≤ max x 0 := le_max_right ..
  have hy : 0 ≤ max y 0 := le_max_right ..
  have hp : 0 < 1+s*max x 0 := by positivity
  have hq : 0 < 1+s*max y 0 := by positivity
  have he : max x 0/(1+s*max x 0) - max y 0/(1+s*max y 0) =
      (max x 0 - max y 0)/((1+s*max x 0)*(1+s*max y 0)) := by
    field_simp
    ring
  refine (root_sq_sub (by positivity) (by positivity)).trans ?_
  rw [he,abs_div,abs_of_pos (mul_pos hp hq)]
  refine (div_le_self (abs_nonneg _) (one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity)))).trans ?_
  simpa only [sub_self,abs_zero,max_eq_left (abs_nonneg (x-y))] using abs_max_sub_max_le_max x 0 y 0

theorem spectral_le {F : Op n → Op n} {f : ℝ → ℝ}
    (hf : ∀ x y, (f x-f y)^2 ≤ |x-y| + |x-y|^2)
    (hF : ∀ K, Probe.Sym K → ∃ b v, Diagonal K b v ∧ Diagonal (F K) b (fun i => f (v i)))
    (hK : Probe.Sym K) (hH : Probe.Sym H) :
    ‖F K - F H‖ ≤ √(n*(n*(‖K-H‖+‖K-H‖^2))) := by
  obtain ⟨b,v,hb,hb'⟩ := hF K hK
  obtain ⟨c,u,hc,hc'⟩ := hF H hH
  refine coordinate_norm_le b c _ (by positivity) fun i j => ?_
  have hw : |⟪b i,c j⟫| ≤ 1 := by
    simpa only [b.orthonormal.norm_eq_one,c.orthonormal.norm_eq_one,one_mul] using
      abs_real_inner_le_norm (b i) (c j)
  have hD : |v i-u j| * |⟪b i,c j⟫| ≤ ‖K-H‖ := by
    rw [← abs_mul,← coordinate_diff hb hc]
    refine (abs_real_inner_le_norm _ _).trans ?_
    simpa only [b.orthonormal.norm_eq_one,c.orthonormal.norm_eq_one,one_mul,mul_one] using
      (K-H).le_opNorm (c j)
  rw [coordinate_diff hb' hc',mul_pow]
  refine (mul_le_mul_of_nonneg_right (hf _ _) (sq_nonneg _)).trans ?_
  rw [add_mul]
  refine add_le_add ?_ ?_
  · refine le_trans ?_ hD
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    nlinarith [sq_abs ⟪b i,c j⟫,abs_nonneg ⟪b i,c j⟫]
  · rw [← sq_abs ⟪b i,c j⟫,← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hD 2

theorem spectral_measurable {F : Op n → Op n} {f : ℝ → ℝ}
    (hf : ∀ x y, (f x-f y)^2 ≤ |x-y| + |x-y|^2)
    (hF : ∀ K, Probe.Sym K → ∃ b v, Diagonal K b v ∧ Diagonal (F K) b (fun i => f (v i)))
    (hz : ∀ K, ¬ Probe.Sym K → F K = 0) : Measurable F := by
  let S := {K : Op n | Probe.Sym K}
  have hc : ContinuousOn F S := by
    intro H hH
    rw [ContinuousWithinAt,tendsto_iff_norm_sub_tendsto_zero]
    have hm : Continuous (fun K : Op n => √(n*(n*(‖K-H‖+‖K-H‖^2)))) := by fun_prop
    refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_
      (g := fun K : Op n => √(n*(n*(‖K-H‖+‖K-H‖^2)))) ?_
    · filter_upwards [self_mem_nhdsWithin] with K hK
      exact spectral_le hf hF hK hH
    · simpa using (hm.continuousWithinAt (s := S) (x := H)).tendsto
  have he : S.piecewise F (fun _ => 0) = F := by
    funext H
    by_cases h : H ∈ S
    · exact Set.piecewise_eq_of_mem _ _ _ h
    · exact (Set.piecewise_eq_of_notMem _ _ _ h).trans (hz _ h).symm
  rw [← he]
  exact hc.measurable_piecewise continuousOn_const (sym_measurable n)

theorem positive_measurable (n : ℕ) : Measurable (fun K : Op n => (positive K).C) := by
  refine spectral_measurable (f := fun x => max x 0) ?_ ?_ ?_
  · intro x y
    have hh : |max x 0-max y 0| ≤ |x-y| := by
      simpa only [sub_self,abs_zero,max_eq_left (abs_nonneg (x-y))] using
        abs_max_sub_max_le_max x 0 y 0
    rw [sq_abs]
    exact (sq_le_sq.mpr hh).trans (le_add_of_nonneg_left (abs_nonneg _))
  · intro K hk
    obtain ⟨v,hv,hc⟩ := positive_spec hk
    refine ⟨_,_,hv,?_⟩
    simpa only [← funext hc] using (positive K).diag_C
  · intro K hk
    simp [positive,hk,Spectrum.C,spectral]

theorem root_measurable (n : ℕ) (hs : 0 ≤ s) :
    Measurable (fun K : Op n => (positive K).J s) := by
  refine spectral_measurable (f := fun x => √(max x 0/(1+s*max x 0))) ?_ ?_ ?_
  · intro x y
    exact (root_difference hs x y).trans (le_add_of_nonneg_right (sq_nonneg _))
  · intro K hk
    obtain ⟨v,hv,hc⟩ := positive_spec hk
    refine ⟨_,_,hv,?_⟩
    simpa only [Spectrum.omega,hc] using (positive K).diag_J s
  · intro K hk
    simp [positive,hk,Spectrum.J,spectral,Spectrum.omega]

end GraphClustering.Spike
end
