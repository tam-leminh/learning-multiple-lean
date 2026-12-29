module

public import GaussianOrderSmooth

/-! The two Gaussian vectors may live on unrelated probability spaces.
Independent copies on the product space preserve each rectangle probability. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory
open scoped Classical ENNReal Topology ProbabilityTheory
namespace GraphClustering.GaussianOrder

variable {ι Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable {μ : Measure Ω} {ν : Measure Ω'} {X : Ω → ι → ℝ} {Y : Ω' → ι → ℝ}

section Lift
variable [Fintype ι] {p : Ω' → Ω}

omit [Fintype ι] in
theorem pull_law (h : HasGaussianLaw X μ) (hp : MeasurePreserving p ν μ) :
    HasGaussianLaw (X ∘ p) ν := by
  have := h.isGaussian_map
  have hl : HasLaw X (μ.map X) μ := ⟨h.aemeasurable,rfl⟩
  exact (hl.comp hp.hasLaw).hasGaussianLaw

theorem pull_mean (h : HasGaussianLaw X μ) (hp : MeasurePreserving p ν μ) (i : ι) :
    (∫ u, X (p u) i ∂ν) = ∫ ω, X ω i ∂μ :=
  hp.hasLaw.integral_comp (coordinate_law h i).integrable.aestronglyMeasurable

theorem pull_cov (h : HasGaussianLaw X μ) (hp : MeasurePreserving p ν μ) (i j : ι) :
    cov[fun u => X (p u) i, fun u => X (p u) j; ν] =
      cov[fun ω => X ω i, fun ω => X ω j; μ] := by
  rw [← covariance_map_fun (μ := ν) (X := fun ω => X ω i) (Y := fun ω => X ω j)
    (Z := p) _ _ hp.measurable.aemeasurable, hp.map_eq]
  · rw [hp.map_eq]
    exact (coordinate_law h i).integrable.aestronglyMeasurable
  rw [hp.map_eq]
  exact (coordinate_law h j).integrable.aestronglyMeasurable

theorem pull_rectangle (h : HasGaussianLaw X μ) (hp : MeasurePreserving p ν μ) (a : ι → ℝ) :
    ν.real {u | ∀ i, X (p u) i ≤ a i} = μ.real {ω | ∀ i, X ω i ≤ a i} := by
  apply hp.measureReal_preimage (s := {ω | ∀ i, X ω i ≤ a i})
  apply h.aemeasurable.nullMeasurableSet_preimage (s := {z | ∀ i, z i ≤ a i})
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => (measurable_pi_apply i) measurableSet_Iic

end Lift

theorem rectangle_covariance [Finite ι] (hX : HasGaussianLaw X μ) (hY : HasGaussianLaw Y ν)
    (hx : ∀ i, (∫ ω, X ω i ∂μ) = 0) (hy : ∀ i, (∫ ω, Y ω i ∂ν) = 0)
    (heq : ∀ i, cov[fun ω => X ω i, fun ω => X ω i; μ] =
      cov[fun ω => Y ω i, fun ω => Y ω i; ν])
    (hle : ∀ i j, i ≠ j → cov[fun ω => X ω i, fun ω => X ω j; μ] ≤
      cov[fun ω => Y ω i, fun ω => Y ω j; ν]) (a : ι → ℝ) :
    μ.real {ω | ∀ i, X ω i ≤ a i} ≤ ν.real {ω | ∀ i, Y ω i ≤ a i} := by
  let _ := Fintype.ofFinite ι
  have := hX.isProbabilityMeasure
  have := hY.isProbabilityMeasure
  have hl : MeasurePreserving Prod.fst (μ.prod ν) μ := measurePreserving_fst
  have hr : MeasurePreserving Prod.snd (μ.prod ν) ν := measurePreserving_snd
  have h : Ordered (μ.prod ν) (X ∘ Prod.fst) (Y ∘ Prod.snd) := by
    refine ⟨pull_law hX hl, pull_law hY hr, indepFun_prod₀ hX.aemeasurable hY.aemeasurable,
      fun i => (pull_mean hX hl i).trans (hx i), fun i => (pull_mean hY hr i).trans (hy i),
      fun i => (pull_cov hX hl i i).trans ((heq i).trans (pull_cov hY hr i i).symm), ?_⟩
    intro i j
    refine (pull_cov hX hl i j).le.trans (le_trans ?_ (pull_cov hY hr i j).symm.le)
    by_cases hij : i = j
    · subst j
      exact (heq i).le
    exact hle i j hij
  exact (pull_rectangle hX hl a).symm.le.trans ((h.rectangle a).trans (pull_rectangle hY hr a).le)

theorem centered_cov [Finite ι] (h : HasGaussianLaw X μ)
    (hx : ∀ i, (∫ ω, X ω i ∂μ) = 0) (i j : ι) :
    cov[fun ω => X ω i, fun ω => X ω j; μ] = ∫ ω, X ω i * X ω j ∂μ := by
  let _ := Fintype.ofFinite ι
  have := h.isProbabilityMeasure
  rw [covariance_eq_sub (coordinate_law h i).memLp_two (coordinate_law h j).memLp_two,
    hx, zero_mul, sub_zero]
  rfl

theorem rectangle [Finite ι] (hX : HasGaussianLaw X μ) (hY : HasGaussianLaw Y ν)
    (hx : ∀ i, (∫ ω, X ω i ∂μ) = 0) (hy : ∀ i, (∫ ω, Y ω i ∂ν) = 0)
    (heq : ∀ i, (∫ ω, (X ω i)^2 ∂μ) = ∫ ω, (Y ω i)^2 ∂ν)
    (hle : ∀ i j, i ≠ j → (∫ ω, X ω i * X ω j ∂μ) ≤ ∫ ω, Y ω i * Y ω j ∂ν)
    (a : ι → ℝ) :
    μ.real {ω | ∀ i, X ω i ≤ a i} ≤ ν.real {ω | ∀ i, Y ω i ≤ a i} := by
  refine rectangle_covariance hX hY hx hy ?_ ?_ a
  · intro i
    rw [centered_cov hX hx, centered_cov hY hy]
    simpa only [sq] using heq i
  intro i j hij
  rw [centered_cov hX hx, centered_cov hY hy]
  exact hle i j hij

end GraphClustering.GaussianOrder
end
