module

public import GaussianOrder
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Basic

/-! For positively correlated scores the event of a high candidate score and
simultaneous low reference scores is bounded by the product of the two probabilities. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory
open scoped Classical Topology ENNReal NNReal RealInnerProductSpace ProbabilityTheory
namespace GraphClustering.ShortGaussian

open GaussianOrder

variable {Ω I J : Type} [MeasurableSpace Ω] [Fintype I] [Fintype J]
variable {μ : Measure Ω} {Z : Ω → J → ℝ} {D : Ω → ℝ} {G : Ω → I → ℝ}

def paired (X : Ω → Option J → ℝ) (w : Ω × Ω) (i : Option J) :=
  X (if i = none then w.1 else w.2) i

theorem paired_law {X : Ω → Option J → ℝ} (h : HasGaussianLaw X μ) :
    HasGaussianLaw (paired X) (μ.prod μ) := by
  have := h.isProbabilityMeasure
  have hp := (indepFun_prod₀ h.aemeasurable h.aemeasurable).hasGaussianLaw
    (pull_law h measurePreserving_fst) (pull_law h measurePreserving_snd)
  let V := Option J → ℝ
  let p (i : Option J) := if i = none then ContinuousLinearMap.fst ℝ V V
    else ContinuousLinearMap.snd ℝ V V
  convert hp.map_fun (ContinuousLinearMap.pi fun i => (ContinuousLinearMap.proj i).comp (p i))
    using 1
  funext w i
  cases i <;> rfl

theorem split_bound {X : Ω → Option J → ℝ} (h : HasGaussianLaw X μ)
    (hm : ∀ i, (∫ ω, X ω i ∂μ) = 0)
    (hc : ∀ i, cov[fun ω => X ω none, fun ω => X ω (some i); μ] ≤ 0) (a : Option J → ℝ) :
    μ.real {ω | ∀ i, X ω i ≤ a i} ≤
      μ.real {ω | X ω none ≤ a none} * μ.real {ω | ∀ i, X ω (some i) ≤ a (some i)} := by
  have := h.isProbabilityMeasure
  have hl : MeasurePreserving Prod.fst (μ.prod μ) μ := measurePreserving_fst
  have hr : MeasurePreserving Prod.snd (μ.prod μ) μ := measurePreserving_snd
  have he : {w | ∀ i, paired X w i ≤ a i} =
      {ω | X ω none ≤ a none} ×ˢ {ω | ∀ i, X ω (some i) ≤ a (some i)} := by
    ext w
    exact ⟨fun hw => ⟨hw none,fun i => hw (some i)⟩,fun hw i => by
      cases i with
      | none => exact hw.1
      | some i => exact hw.2 i⟩
  refine (rectangle_covariance h (paired_law h) hm ?_ ?_ ?_ a).trans_eq ?_
  · intro i
    cases i with
    | none => exact (pull_mean h hl none).trans (hm none)
    | some i => exact (pull_mean h hr (some i)).trans (hm _)
  · intro i
    cases i with
    | none => exact (pull_cov h hl none none).symm
    | some i => exact (pull_cov h hr (some i) (some i)).symm
  · intro i j hij
    cases i with
    | none =>
      cases j with
      | none => exact (hij rfl).elim
      | some j => exact (hc j).trans_eq (covariance_fst_snd_prod
          (coordinate_law h none).memLp_two (coordinate_law h (some j)).memLp_two).symm
    | some i =>
      cases j with
      | none =>
        rw [covariance_comm, covariance_comm (μ := μ.prod μ)]
        exact (hc i).trans_eq (covariance_fst_snd_prod
          (coordinate_law h none).memLp_two (coordinate_law h (some i)).memLp_two).symm
      | some j => exact (pull_cov h hr (some i) (some j)).symm.le
  rw [he, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]
  rfl

theorem read_law (h : HasGaussianLaw G μ) (w : J → I) :
    HasGaussianLaw (fun ω j => G ω (w j)) μ :=
  h.map_fun (ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (w j))

theorem anti (h : HasGaussianLaw G μ) (hm : ∀ i, (∫ ω, G ω i ∂μ) = 0)
    (i : I) (w : J → I) (hc : ∀ j, 0 ≤ cov[fun ω => G ω i, fun ω => G ω (w j); μ])
    (u : ℝ) (a : J → ℝ) :
    μ.real {ω | u ≤ G ω i ∧ ∀ j, G ω (w j) ≤ a j} ≤
      μ.real {ω | u ≤ G ω i} * μ.real {ω | ∀ j, G ω (w j) ≤ a j} := by
  let X (ω : Ω) : Option J → ℝ := fun j => j.elim (-(G ω i)) (fun k => G ω (w k))
  let v : Option J → ℝ := fun j => j.elim (-u) a
  have hx : HasGaussianLaw X μ := by
    let p : Option J → (I → ℝ) →L[ℝ] ℝ := fun j => j.elim
      (-(ContinuousLinearMap.proj i)) (fun k => ContinuousLinearMap.proj (w k))
    convert h.map_fun (ContinuousLinearMap.pi p) using 1
    funext ω j
    cases j <;> rfl
  have he : {ω | u ≤ G ω i ∧ ∀ j, G ω (w j) ≤ a j} = {ω | ∀ j, X ω j ≤ v j} := by
    ext ω
    exact ⟨fun hω j => by
      cases j with
      | none => exact neg_le_neg hω.1
      | some j => exact hω.2 j, fun hω => ⟨neg_le_neg_iff.mp (hω none), fun j => hω (some j)⟩⟩
  rw [he]
  refine (split_bound hx ?_ ?_ v).trans_eq ?_
  · intro j
    cases j with
    | none => exact (integral_neg _).trans (by rw [hm, neg_zero])
    | some j => exact hm (w j)
  · intro j
    exact (covariance_neg_left (X := fun ω => G ω i) (Y := fun ω => G ω (w j)) (μ := μ)).le.trans
      (neg_nonpos.mpr (hc j))
  simp [X,v]

theorem tail (h : HasGaussianLaw D μ) (hd : (∫ ω, D ω ∂μ) = 0) (u : ℝ) :
    μ.real {ω | u ≤ D ω} ≤ exp (cov[D,D; μ]/2 - u) := by
  have hl : HasLaw D (gaussianReal 0 (Var[D; μ]).toNNReal) μ :=
    ⟨h.aemeasurable,h.map_eq_gaussianReal.trans (by rw [hd])⟩
  rw [hl.measureReal_eq (p := fun x => u ≤ x) measurableSet_Ici]
  have ht := measure_ge_le_exp_mul_mgf (X := id) u zero_le_one
    (integrable_exp_mul_gaussianReal (μ := 0) (v := (Var[D; μ]).toNNReal) 1)
  rw [mgf_gaussianReal HasLaw.id, ← exp_add, Real.coe_toNNReal _ (variance_nonneg _ _)] at ht
  rw [covariance_self h.aemeasurable]
  refine ht.trans_eq (congrArg exp ?_)
  ring

end GraphClustering.ShortGaussian
end
