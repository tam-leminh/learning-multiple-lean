module

public import GaussianSurviveEnvelope

/-! Apply the Gaussian rectangle comparison of Lemma 16(i) to the
two branches with a shared starting Gaussian and separate initial increments. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset Filter
namespace GraphClustering.GaussianSurvive

open Real MeasureTheory ProbabilityTheory GaussianOrder
open scoped Topology NNReal ENNReal Classical ProbabilityTheory

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω}
  {X : Ω → ι → ℝ} {R : ι → ι → ℝ} {k r : ℝ}


variable {Δ : Type*} [MeasurableSpace Δ] {Q : Measure Δ}
    {Z : Δ → Bool × ι → ℝ}

theorem compare (hx : Centered P X R) (he : Envelope P X k (1/2)) (s t : ℝ≥0)
    (hz : HasGaussianLaw Z Q) (hm : ∀ i, (∫ ω, Z ω i ∂Q) = 0)
    (hs : ∀ (b : Bool) (i j : ι), cov[fun ω => Z ω (b,i), fun ω => Z ω (b,j); Q] =
      (t:ℝ) + ((s:ℝ) + R i j))
    (hc : ∀ i j : ι, cov[fun ω => Z ω (true,i), fun ω => Z ω (false,j); Q] ≤ (t:ℝ))
    (y : ℝ) :
    Q.real {ω | ∀ i, Z ω i ≤ y} ≤ k^2 * exp (y + t/2 + s/4) := by
  let _ := hx.gauss.isProbabilityMeasure
  have hu := hx.shift_law s
  have hv := hu.pair_law
  have hw := hv.shift_law t
  have hb := (((he.shift_bound hx s).pair_bound).shift_bound hv t) y
  refine le_trans (rectangle_covariance hz hw.gauss hm hw.mean ?_ ?_ (fun _ => y))
    (hb.trans_eq ?_)
  · rintro ⟨b,i⟩
    rw [hw.covar,hs]
    simp only [blocks,↓reduceIte]
  · rintro ⟨b,i⟩ ⟨d,j⟩ _
    rw [hw.covar]
    by_cases h : b = d
    · subst d
      rw [hs]
      simp only [blocks,↓reduceIte,le_refl]
    · simp only [blocks,h,↓reduceIte,add_zero]
      cases b <;> cases d <;> try contradiction
      · rw [covariance_comm]
        exact hc j i
      · exact hc i j
  · rw [mul_pow,sq (exp _),← exp_add,mul_assoc (k^2),← exp_add,
      mul_assoc,← exp_add]
    congr 2
    ring

theorem marginal (hx : HasGaussianLaw X P) (i : ι) (t : ℝ≥0)
    (hm : (∫ ω, X ω i ∂P) = 0)
    (hv : cov[fun ω => X ω i,fun ω => X ω i;P] = (t:ℝ)) (y : ℝ) :
    P.real {ω | X ω i ≤ y} ≤ exp (y + t/2) := by
  let _ := hx.isProbabilityMeasure
  have hg := coordinate_law hx i
  have hl : HasLaw (fun ω => X ω i) (gaussianReal 0 t) P := by
    rw [covariance_self hg.aemeasurable] at hv
    refine ⟨hg.aemeasurable,?_⟩
    rw [hg.map_eq_gaussianReal,hm,hv,toNNReal_coe]
  have hi : Integrable (fun ω => exp (-1 * X ω i)) P :=
    hl.integrable_comp (integrable_exp_mul_gaussianReal _)
  refine (measure_le_le_exp_mul_mgf y (by norm_num : (-1:ℝ) ≤ 0) hi).trans_eq ?_
  rw [mgf_gaussianReal hl,← exp_add]
  congr 1
  ring

theorem reindex {κ : Type*} [Fintype κ] (hx : HasGaussianLaw X P) (f : κ → ι) :
    HasGaussianLaw (fun ω i => X ω (f i)) P := by
  let L : (ι → ℝ) →L[ℝ] (κ → ℝ) := .pi fun i => ContinuousLinearMap.proj (f i)
  exact hx.map L

end GraphClustering.GaussianSurvive
end
