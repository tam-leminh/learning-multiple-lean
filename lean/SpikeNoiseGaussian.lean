module

public import GaussianOrder
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import ProbeDiagonal

/-! Gaussian comparison of maxima of two sums of independent standard Gaussian linear forms. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory
open scoped Classical Topology ENNReal NNReal RealInnerProductSpace ProbabilityTheory
namespace GraphClustering.Spike

open GraphClustering.Probe InnerProductSpace ContinuousLinearMap

variable {E F E' F' : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
variable [NormedAddCommGroup E'] [NormedAddCommGroup F']
variable [InnerProductSpace ℝ E] [InnerProductSpace ℝ F]
variable [InnerProductSpace ℝ E'] [InnerProductSpace ℝ F']
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
variable [FiniteDimensional ℝ E'] [FiniteDimensional ℝ F']
variable [MeasurableSpace E] [MeasurableSpace F] [MeasurableSpace E'] [MeasurableSpace F']
variable [BorelSpace E] [BorelSpace F] [BorelSpace E'] [BorelSpace F']
variable {ι : Type} [Fintype ι]

theorem standard_pair :
    MeasurePreserving (WithLp.toLp 2)
      ((stdGaussian E).prod (stdGaussian F)) (stdGaussian (WithLp 2 (E × F))) := by
  refine ⟨WithLp.measurable_toLp _ _,?_⟩
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_prod,charFun_stdGaussian,charFun_stdGaussian,charFun_stdGaussian,
    ← Complex.exp_add,← Complex.ofReal_pow ‖t‖,WithLp.prod_norm_sq_eq_of_L2]
  congr 1
  push_cast
  change -(‖t.ofLp.1‖ : ℂ)^2/2 + -(‖t.ofLp.2‖ : ℂ)^2/2 =
    -((‖t.ofLp.1‖ : ℂ)^2 + (‖t.ofLp.2‖ : ℂ)^2)/2
  ring

def linearFamily (U : ι → E) (ω : E) (i : ι) := ⟪U i,ω⟫

theorem linear_gauss (U : ι → E) : HasGaussianLaw (linearFamily U) (stdGaussian E) := by
  have hp : HasGaussianLaw id (stdGaussian E) := HasLaw.id.hasGaussianLaw
  exact hp.map_fun (ContinuousLinearMap.pi (fun i => innerSL ℝ (U i)))

omit [Fintype ι] in
theorem linear_mean (U : ι → E) (i : ι) :
    (∫ ω, linearFamily U ω i ∂stdGaussian E) = 0 :=
  integral_strongDual_stdGaussian (innerSL ℝ (U i))

omit [Fintype ι] in
theorem linear_cross (U : ι → E) (i j : ι) :
    cov[fun ω => linearFamily U ω i,fun ω => linearFamily U ω j;stdGaussian E] =
      ⟪U i,U j⟫ := by
  unfold linearFamily
  rw [← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,covarianceBilin_stdGaussian]
  rfl

def pairFamily (U : ι → E) (V : ι → F) (ω : E × F) (i : ι) :=
  ⟪U i,ω.1⟫ + ⟪V i,ω.2⟫

def joint (U : ι → E) (V : ι → F) (i : ι) :=
  WithLp.toLp 2 (U i,V i)

theorem pair_event (U : ι → E) (V : ι → F) (t : ℝ) :
    ((stdGaussian E).prod (stdGaussian F)).real {ω | ∀ i, pairFamily U V ω i ≤ t} =
      (stdGaussian (WithLp 2 (E × F))).real {ω | ∀ i, linearFamily (joint U V) ω i ≤ t} := by
  have he (ω : E × F) (i : ι) :
      pairFamily U V ω i = linearFamily (joint U V) (WithLp.toLp 2 ω) i := by
    rw [linearFamily,WithLp.prod_inner_apply]
    rfl
  simp_rw [he]
  exact GaussianOrder.pull_rectangle (linear_gauss (joint U V)) standard_pair (fun _ => t)

theorem pair_comparison (U : ι → E) (V : ι → F) (U' : ι → E') (V' : ι → F')
    (heq : ∀ i, ⟪U i,U i⟫ + ⟪V i,V i⟫ = ⟪U' i,U' i⟫ + ⟪V' i,V' i⟫)
    (hle : ∀ i j, ⟪U i,U j⟫ + ⟪V i,V j⟫ ≤ ⟪U' i,U' j⟫ + ⟪V' i,V' j⟫) (t : ℝ) :
    ((stdGaussian E).prod (stdGaussian F)).real {ω | ∀ i, pairFamily U V ω i ≤ t} ≤
      ((stdGaussian E').prod (stdGaussian F')).real {ω | ∀ i, pairFamily U' V' ω i ≤ t} := by
  rw [pair_event,pair_event]
  refine GaussianOrder.rectangle_covariance (linear_gauss _) (linear_gauss _)
    (linear_mean _) (linear_mean _) ?_ ?_ (fun _ => t)
  · intro i
    rw [linear_cross,linear_cross,WithLp.prod_inner_apply,WithLp.prod_inner_apply]
    exact heq i
  intro i j _
  rw [linear_cross,linear_cross,WithLp.prod_inner_apply,WithLp.prod_inner_apply]
  exact hle i j

omit [FiniteDimensional ℝ E] in
theorem pair_event_measurable (U : ι → E) (V : ι → F) (t : ℝ) :
    MeasurableSet {ω | ∀ i, pairFamily U V ω i ≤ t} := by
  rw [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  have hc : Continuous (fun ω => pairFamily U V ω i) := by unfold pairFamily; fun_prop
  exact measurableSet_le hc.measurable measurable_const

theorem pair_tail (U : ι → E) (V : ι → F) (U' : ι → E') (V' : ι → F')
    (heq : ∀ i, ⟪U i,U i⟫ + ⟪V i,V i⟫ = ⟪U' i,U' i⟫ + ⟪V' i,V' i⟫)
    (hle : ∀ i j, ⟪U i,U j⟫ + ⟪V i,V j⟫ ≤ ⟪U' i,U' j⟫ + ⟪V' i,V' j⟫) (t : ℝ) :
    ((stdGaussian E').prod (stdGaussian F')).real {ω | ∃ i, t < pairFamily U' V' ω i} ≤
      ((stdGaussian E).prod (stdGaussian F)).real {ω | ∃ i, t < pairFamily U V ω i} := by
  have he := sub_le_sub_left (pair_comparison U V U' V' heq hle t) 1
  rw [← probReal_compl_eq_one_sub (pair_event_measurable U V t),
    ← probReal_compl_eq_one_sub (pair_event_measurable U' V' t)] at he
  simpa only [Set.compl_ofPred,not_forall,not_le] using he

end GraphClustering.Spike
end
