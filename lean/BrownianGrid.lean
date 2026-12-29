module

public import Corollary23Rate
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.BrownianMotion.Basic

/-! Finite-dimensional Brownian laws on arbitrary grids, including zero and repeated times. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory ProbabilityTheory.BrownianReal
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.GaussianPath

variable {I : Type} [Fintype I]


def support (t : I → ℝ≥0) := univ.image t

def point (t : I → ℝ≥0) (i : I) : ↥(support t) := ⟨t i,mem_image_of_mem t (mem_univ i)⟩

def read (t : I → ℝ≥0) (x : ↥(support t) → ℝ) (i : I) := x (point t i)

theorem read_meas (t : I → ℝ≥0) : Measurable (read t) :=
  Measurable.of_eval fun i => measurable_pi_apply (point t i)

def grid (t : I → ℝ≥0) : Measure (I → ℝ) :=
  (projectiveFamily (support t)).map (read t)

instance grid_probability (t : I → ℝ≥0) : IsProbabilityMeasure (grid t) :=
  (Measure.isProbabilityMeasure_map_iff (read_meas t).aemeasurable).mpr inferInstance

theorem brownian_grid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (h : IsPreBrownianReal W P) (t : I → ℝ≥0) :
    HasLaw (fun ω i => W (t i) ω) (grid t) P :=
  (show HasLaw (read t) (grid t) (projectiveFamily (support t)) from
    ⟨(read_meas t).aemeasurable,rfl⟩).comp (h.hasLaw (support t))

def form (b : I → ℝ) (x : I → ℝ) := ∑ i, b i*x i

theorem form_meas (b : I → ℝ) : Measurable (form b) :=
  measurable_fun_sum _ fun i _ => measurable_const.mul (measurable_pi_apply i)

theorem proj_ext {μ ν : Measure (I → ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ b : I → ℝ, μ.map (form b) = ν.map (form b)) : μ = ν := by
  apply Measure.ext_of_charFunDual
  ext L
  rw [charFunDual_eq_charFun_map_one,charFunDual_eq_charFun_map_one]
  let b := fun i => L (Pi.single i 1)
  have he : ⇑L = form b := by
    funext x
    calc
      L x = L (∑ i, Pi.single i (x i)) := congrArg L (univ_sum_single x).symm
      _ = form b x := by
        rw [map_sum,form]
        refine sum_congr rfl fun i _ => ?_
        have hi : Pi.single i (x i) = x i • (Pi.single i 1 : I → ℝ) := by
          ext j
          by_cases hj : j = i <;> simp [hj]
        rw [hi,map_smul,smul_eq_mul,mul_comm]
  rw [he,h b]

def energy (t : I → ℝ≥0) (b : I → ℝ) :=
  ∑ i, ∑ j, b i * b j * (min (t i) (t j) : ℝ≥0)

theorem read_gaussian (t : I → ℝ≥0) (b : I → ℝ) :
    HasGaussianLaw (fun x => ∑ i, b i * read t x i) (projectiveFamily (support t)) := by
  let L : (↥(support t) → ℝ) →L[ℝ] ℝ := ∑ i, b i • ContinuousLinearMap.proj (point t i)
  have hh := (IsGaussian.hasGaussianLaw_id (μ := projectiveFamily (support t))).map L
  simpa only [L,Function.comp_def,id_eq,sum_apply,
    smul_apply,ContinuousLinearMap.proj_apply,smul_eq_mul,read] using hh

theorem grid_form (t : I → ℝ≥0) (b : I → ℝ) :
    (grid t).map (form b) = gaussianReal 0 (energy t b).toNNReal := by
  let P := projectiveFamily (support t)
  have hm (i : I) : MemLp (fun x => read t x i) 2 P :=
    ((IsGaussian.hasGaussianLaw_id (μ := P)).eval (point t i)).memLp_two
  rw [grid,Measure.map_map (form_meas b) (read_meas t)]
  change (projectiveFamily (support t)).map (fun x => ∑ i, b i * read t x i) = _
  rw [(read_gaussian t b).map_eq_gaussianReal,
    integral_finsetSum _ (fun i _ => ((hm i).integrable (by norm_num)).const_mul _),
    variance_fun_sum_mul hm]
  have hzero (i : I) :
      (∫ x, b i * read t x i ∂projectiveFamily (support t)) = 0 := by
    rw [integral_const_mul]
    exact (congrArg (b i * ·) (integral_eval_projectiveFamily (support t) (point t i))).trans (mul_zero _)
  unfold P
  simp only [hzero,sum_const_zero]
  refine congrArg (fun r : ℝ => gaussianReal 0 r.toNNReal) ?_
  unfold energy Matrix.mulVec dotProduct
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [Matrix.of_apply,read,covariance_eval_projectiveFamily,point]
  ring

end GraphClustering.GaussianPath
end
