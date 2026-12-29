module

public import FewSmall
public import IntervalMatrix

/-! The three-group sampling experiment is measurable in the three row variances. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Probe GraphClustering.Angular GraphClustering.Replicate
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Few

variable {m n d j p : ℕ} {L b A c₀ l r V C ξ : ℝ} {levels ε : ℕ → ℝ}
variable {Θ : Type} [MeasurableSpace Θ] {θ : Θ → Three.Law} {μ : Measure Θ}


theorem variable_feature {x : Θ → E n} {t : Θ → E p} {f : Θ → ℝ}
    (hx : Measurable x) (ht : Measurable t) (hf : Measurable f) :
    Measurable fun u => feature (f u) (x u) (t u) :=
  (measurable_const.mul hf).sqrt.smul (outer_continuous.measurable.comp
    ((hx.const_smul (√n)⁻¹).prodMk (ht.const_smul (√p)⁻¹)))

theorem mnu (hq : Measurable fun x => (θ x).q) : Measurable fun x => (θ x).ν := by
  have he (x : Θ) : (θ x).ν = (Three.mag (θ x).q)⁻¹ := by
    exact eq_inv_of_mul_eq_one_left (θ x).calibration
  simp_rw [he]
  unfold Three.mag Three.dot
  exact ((measurable_fun_sum _ fun k _ =>
    ((measurable_pi_apply k).comp hq).mul ((measurable_pi_apply k).comp hq)).div_const 3).sqrt.inv

theorem cdiag : Continuous (Three.diag (n := n)) := by
  let f : (Fin n → ℝ) →ₗ[ℝ] Op n :=
    { toFun := Three.diag
      map_add' := by intro x y; ext z i; simp [Three.diag_apply,add_mul]
      map_smul' := by intro c x; ext z i; simp [Three.diag_apply,mul_assoc] }
  exact f.continuous_of_finiteDimensional

theorem mgroup_gate (hq : Measurable fun x => (θ x).q) (rows : Three.Rows n) (p : ℕ) (K : ℝ) :
    MeasurableSet {a : Θ × E p × E n | Three.Keep rows (θ a.1) K a.2.1 a.2.2} := by
  simp only [Three.Keep,Three.Radial,Three.Typical,Set.ofPred_forall,Set.ofPred_and,
    ← Real.norm_eq_abs,Three.block_eq]
  apply MeasurableSet.inter
  · exact measurableSet_le ((measurable_snd.fst.norm.pow_const 2).sub measurable_const).norm
      measurable_const
  · exact MeasurableSet.iInter fun k => measurableSet_le
      (((measurable_pi_apply k).comp (hq.comp measurable_fst)).mul
        ((Three.mdeviation (rows.part k)).comp measurable_snd.snd)).norm measurable_const

theorem matrix_process (hq : Measurable fun x => (θ x).q)
    (rows : Three.Rows n) (p : ℕ) (K : ℝ) : Process (Interval.matrix θ rows p K) := by
  have hg := mgroup_gate hq rows p (Three.margin K)
  refine ⟨measurable_const,?_,fun _ => hg,fun _ => measurable_const,
    fun _ => Measurable.ite hg measurable_const measurable_const,?_,measurable_snd.fst,?_⟩
  · intro x
    change IsProbabilityMeasure (groupSource p n)
    have hm : Measurable fun x : E p × E n => ((),x) := measurable_const.prodMk measurable_id
    exact ⟨by rw [groupSource,Measure.map_apply hm MeasurableSet.univ,Set.preimage_univ,
      measure_univ]⟩
  · have hr : Measurable fun x => Three.scaleRows rows (θ x) :=
      cdiag.measurable.comp (Measurable.of_eval fun i =>
        ((measurable_pi_apply (rows.loc i)).comp hq).sqrt)
    have hc : Continuous fun x : Op n × E n => x.1 x.2 := by fun_prop
    exact variable_feature (hc.measurable.comp ((hr.comp measurable_fst).prodMk measurable_snd.snd))
      measurable_snd.fst ((mnu hq).comp measurable_fst)
  · intro o
    exact cdiag.measurable.comp (Measurable.of_eval fun i =>
      (mnu hq).mul ((measurable_pi_apply (rows.loc i)).comp hq))

omit [MeasurableSpace Θ] in
theorem matrix_weights (rows : Three.Rows n) (p : ℕ) (K b : ℝ) (x : Θ) (hn : 0 < n) :
    Weights (Interval.matrix θ rows p K x) (max 44 b) := by
  intro u _
  refine ⟨group_weight rows (θ x) (),(div_le_iff₀ (by positivity : (0:ℝ) < n)).mpr ?_⟩
  exact (Three.fourth_bound rows (θ x)).trans (mul_le_mul_of_nonneg_right
    (le_max_of_le_left (by norm_num : (16:ℝ) ≤ 44)) (by positivity))

theorem widen (hs : Side n p b) (hc : b ≤ C) : Side n p C :=
  ⟨hs.hn,hs.hp,hs.aspect.trans (mul_le_mul_of_nonneg_right hc (by positivity)),
    hs.reverse.trans (mul_le_mul_of_nonneg_right hc (by positivity))⟩

end GraphClustering.Few
end
