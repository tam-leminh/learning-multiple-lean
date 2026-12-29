module

public import ProbeMGF

/-! Conditional scalar Gaussian laws and exponential tail estimates. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real InnerProductSpace ContinuousLinearMap
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Probe

variable {n p i : ℕ}


/-- The variance includes the contributions of both halves of a query. -/
theorem linear_law (a : E n) (b : E p) :
    ((stdGaussian (E n)).prod (stdGaussian (E p))).map
      (fun z => ⟪a,z.1⟫ + ⟪b,z.2⟫) =
        gaussianReal 0 (‖a‖^2 + ‖b‖^2).toNNReal := by
  let μ := (stdGaussian (E n)).prod (stdGaussian (E p))
  let f := fun z : WithLp 2 (E n × E p) => ⟪a,z.ofLp.1⟫ + ⟪b,z.ofLp.2⟫
  have hf : Measurable f := by
    have h := WithLp.measurable_ofLp 2 (E n × E p)
    have h' : Continuous (fun z : E n × E p => ⟪a,z.1⟫ + ⟪b,z.2⟫) := by fun_prop
    exact h'.measurable.comp h
  change (μ.map (f ∘ WithLp.toLp 2)) = _
  rw [← Measure.map_map hf (WithLp.measurable_toLp _ _)]
  apply Measure.ext_of_charFun
  funext t
  rw [char_transpose _ _ hf t (WithLp.toLp 2 (t • a,t • b)) (by
    intro z
    rw [WithLp.prod_inner_apply,Real.inner_apply]
    simp only [f, real_inner_smul_right]
    rw [real_inner_comm a,real_inner_comm b]
    ring), charFun_prod, charFun_stdGaussian, charFun_stdGaussian, charFun_gaussianReal,
    ← Complex.exp_add,Real.coe_toNNReal _ (by positivity)]
  congr 1
  simp only [norm_smul,Real.norm_eq_abs, ← Complex.ofReal_pow,mul_pow,sq_abs]
  push_cast
  ring

theorem mex {Ω : Type} [MeasurableSpace Ω] {g : Ω → ℝ} (hg : Measurable g) :
    Measurable (fun z => ex (g z)) := hg.exp.ennreal_ofReal

theorem ex_tail {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {g : Ω → ℝ}
    (hg : Measurable g) {a b c : ℝ} (h : (∫⁻ z, ex (g z) ∂μ) ≤ ex a)
    (hbc : a - b ≤ c) : μ {z | b ≤ g z} ≤ ex c := by
  refine (measure_mono (show {z | b ≤ g z} ⊆ {z | ex b ≤ ex (g z)} from
    fun z hz => ex_mono hz)).trans ?_
  refine (meas_ge_le_lintegral_div (mex hg).aemeasurable (ex_pos _).ne' (ex_finite _)).trans ?_
  rw [ENNReal.div_le_iff (ex_pos _).ne' (ex_finite _),← ex_mul]
  exact h.trans (ex_mono (sub_le_iff_le_add.mp hbc))

theorem ex_abs_tail {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {g : Ω → ℝ}
    (hg : Measurable g) {a b c t : ℝ} (ht : 0 < t)
    (h : ∀ u : ℝ, |u| = t → (∫⁻ z, ex (u * g z) ∂μ) ≤ ex a)
    (hbc : a - t*b ≤ c) : μ {z | b ≤ |g z|} ≤ 2 * ex c := by
  have hu (u : ℝ) (hu : |u| = t) :=
    ex_tail (show Measurable (fun z => u * g z) from measurable_const.mul hg) (h u hu) hbc
  have h₁ := hu t (abs_of_pos ht)
  have h₂ := hu (-t) (by rw [abs_neg,abs_of_pos ht])
  rw [two_mul]
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans (add_le_add h₁ h₂))
  intro z hz
  change b ≤ |g z| at hz
  rcases le_abs.mp hz with h|h
  · exact Or.inl (mul_le_mul_of_nonneg_left h ht.le)
  · exact Or.inr (show t*b ≤ -t * g z by nlinarith)

theorem linear_mgf (l : E n) (t : ℝ) :
    (∫⁻ z, ex (t * ⟪l,z⟫) ∂stdGaussian (E n)) ≤ ex (t^2 * ‖l‖^2) := by
  have h := quadratic_mgf (T := (0 : Op n)) (by intro x y; simp) l (t := t) (by simp)
  simpa using h

end GraphClustering.Probe
end
