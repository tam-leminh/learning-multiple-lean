module

public import TrialRaw

/-! One fixed trial uses a single independent starting vector. The new
Gaussian feature matrix can be shared by all trials since the argument
only uses the marginal distribution at each designated level. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
namespace GraphClustering.TrialSearch

open MeasureTheory ProbabilityTheory Real LocalLaw
open scoped RealInnerProductSpace

variable {ℓ n p k : ℕ} {B₂ σ : ℝ}

theorem gaussian_mix {a b : ℝ} (hab : a^2 + b^2 = 1) :
    MeasurePreserving (fun z : Angular.Data n p × Angular.Data n p => a • z.1 + b • z.2)
      ((stdGaussian (Angular.Data n p)).prod (stdGaussian (Angular.Data n p)))
      (stdGaussian (Angular.Data n p)) := by
  let V := Angular.Data n p
  let μ := (stdGaussian V).prod (stdGaussian V)
  let f := fun z : WithLp 2 (V × V) => a • z.ofLp.1 + b • z.ofLp.2
  have he : Continuous (fun z : V × V => a • z.1 + b • z.2) := by fun_prop
  have hf : Measurable f := he.measurable.comp (WithLp.measurable_ofLp 2 _)
  refine ⟨he.measurable, ?_⟩
  change μ.map (f ∘ WithLp.toLp 2) = _
  rw [← Measure.map_map hf (WithLp.measurable_toLp _ _)]
  apply Measure.ext_of_charFun
  funext t
  rw [Probe.char_transpose _ _ hf t (WithLp.toLp 2 (a • t,b • t)) (by
    intro z
    rw [WithLp.prod_inner_apply]
    simp only [f,inner_add_left,real_inner_smul_left,real_inner_smul_right]),
    charFun_prod, charFun_stdGaussian, charFun_stdGaussian, charFun_stdGaussian,
    ← Complex.exp_add]
  congr 1
  have hp : ‖a • t‖^2 + ‖b • t‖^2 = ‖t‖^2 := by
    simp only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,← add_mul,hab,one_mul]
  rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_pow]
  have h := congrArg Complex.ofReal hp
  rw [Complex.ofReal_add] at h
  rw [← h]
  ring

theorem attenuated_preserving (_hσ : 0 ≤ σ) (hσ' : σ ≤ 1) :
    MeasurePreserving (Function.uncurry (attenuated (n := n) (p := p) σ))
      ((stdGaussian (Angular.Data n p)).prod (stdGaussian (Angular.Data n p)))
      (Probe.noise (Fin n) (Fin p)) := by
  have hs : √σ ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one, by simpa using hσ'⟩
  have he : (√(√σ))^2 + (√(1-√σ))^2 = 1 := by
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (sub_nonneg.mpr hs), add_sub_cancel]
  have hm : MeasurePreserving Probe.matrix (stdGaussian (Angular.Data n p))
      (Probe.noise (Fin n) (Fin p)) := ⟨Probe.matrix_continuous.measurable,rfl⟩
  exact hm.comp (gaussian_mix he)

theorem attenuated_sub_spike (P : Population ℓ) (d : Base ℓ n p k B₂) (z : Extra ℓ n p)
    (σ : ℝ) : attenuated σ (features P d z) z.2.1 - (spike P d σ).mat =
      attenuated σ z.1 z.2.1 := by
  have he : Replicate.data (spike P d σ) =
      √(√σ) • Likelihood.signal P d.1.1 d.1.2.1.1 d.1.2.2 := by
    rw [spike, Replicate.graphX, Replicate.spike_feature, Likelihood.signal,
      Angular.feature, Angular.feature, ← mul_assoc,
      Real.sqrt_mul (mul_nonneg (Real.sqrt_nonneg _) P.strength.le),
      smul_smul, mul_comm (√(√σ))]
  rw [← Replicate.data_matrix, he, attenuated, features, smul_add,
    add_right_comm, Replicate.matrix_add, add_sub_cancel_right]
  rfl

theorem trial_preserving (P : Population ℓ) (d : Base ℓ n p k B₂) (j : Slot ℓ n)
    (hσ : 0 ≤ σ) (hσ' : σ ≤ 1) :
    MeasurePreserving (fun z : Extra ℓ n p =>
      (z.2.2 j, attenuated σ (features P d z) z.2.1 - (spike P d σ).mat))
        (extraLaw ℓ n p) (law n p) := by
  simp only [attenuated_sub_spike]
  let Z := stdGaussian (Angular.Data n p)
  let X := fun _ : Slot ℓ n => stdGaussian (Probe.E p)
  have h₁ := (measurePreserving_prodAssoc Z Z (Measure.pi X)).symm _
  have h₂ := (Measure.measurePreserving_swap (μ := Z.prod Z) (ν := Measure.pi X)).comp h₁
  exact ((measurePreserving_eval X j).prod (attenuated_preserving hσ hσ')).comp h₂

/-- Test the raw attenuated observation at a fixed slot. The marginal
distribution suffices even for the union bound over a common seed. -/
theorem miss_le (P : Population ℓ) (d : Base ℓ n p k B₂) (j : Slot ℓ n)
    (hσ : 0 ≤ σ) (hσ' : σ ≤ 1) (t : Params) (r : ℝ) (H : Probe.Op n) :
    extraLaw ℓ n p {z |
      (far r ((spike P d σ).rate H) ∧
        accepts t r H (z.2.2 j) (attenuated σ (features P d z) z.2.1)) ∨
      (near r ((spike P d σ).rate H) ∧
        ¬ accepts t r H (z.2.2 j) (attenuated σ (features P d z) z.2.1))} ≤
      law n p (miss t r (spike P d σ) H) := by
  have hm : MeasurableSet {z : Probe.Sample n p |
      accepts t r H z.1 (z.2 + (spike P d σ).mat)} :=
    measurable_accepts (measurable_const (a := H)) measurable_fst
      (measurable_snd.add_const (spike P d σ).mat) t r
  have hc (U : Prop) : MeasurableSet {_z : Probe.Sample n p | U} := by
    by_cases hu : U <;> simp [hu]
  have he : MeasurableSet (miss t r (spike P d σ) H) :=
    ((hc (far r ((spike P d σ).rate H))).inter hm).union
      ((hc (near r ((spike P d σ).rate H))).inter hm.compl)
  rw [← (trial_preserving P d j hσ hσ').measure_preimage he.nullMeasurableSet]
  refine measure_mono fun z hz => ?_
  simp only [miss,Set.mem_preimage,Set.mem_ofPred_eq,sub_add_cancel]
  exact hz

end GraphClustering.TrialSearch
end
