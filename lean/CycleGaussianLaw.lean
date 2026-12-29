module

public import CycleGaussian

/-! Appendix P, (56). Every linear projection of the comparison vector
has exactly the centered normal distribution with the stated quadratic
form as its variance. This covers zero variance and coinciding scores. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset

namespace GraphClustering.Cycle

variable {σ : Type*} [Fintype σ]

theorem linear_noise_law (b : σ → ℝ) :
    (noise σ).map (fun z => ∑ k, b k * z k) =
      gaussianReal 0 (∑ k, b k ^ 2).toNNReal := by
  have : IsProbabilityMeasure (noise σ) := by unfold noise; infer_instance
  apply Measure.ext_of_charFun
  funext t
  have hm : Measurable (fun z : σ → ℝ => ∑ k, b k * z k) := by
    apply Finset.measurable_fun_sum
    exact fun k _ => measurable_const.mul (measurable_pi_apply k)
  rw [charFun_apply_real, integral_map hm.aemeasurable (by fun_prop)]
  have he (z : σ → ℝ) :
      Complex.exp ((t:ℂ) * (∑ k, b k * z k : ℝ) * Complex.I) =
        ∏ k, Complex.exp (((t * b k : ℝ) : ℂ) * z k * Complex.I) := by
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, mul_sum, sum_mul,
      ← Complex.exp_sum, mul_assoc]
  simp_rw [he]
  rw [noise, integral_fintype_prod_eq_prod (E := fun _ => ℝ)
    (fun k x => Complex.exp (((t * b k : ℝ) : ℂ) * x * Complex.I))]
  simp_rw [← charFun_apply_real, charFun_gaussianReal]
  rw [← Complex.exp_sum, Real.coe_toNNReal _ (sum_nonneg (fun _ _ => sq_nonneg _))]
  simp only [Complex.ofReal_zero, NNReal.coe_one, Complex.ofReal_one, mul_zero, zero_mul,
    one_mul, zero_sub, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow,
    sum_mul, sum_div, sum_neg_distrib, mul_pow]
  simp only [mul_comm ((t:ℂ) ^ 2)]

private theorem noise_memLp (k : σ) :
    MemLp (fun z => z k) 2 (noise σ) :=
  (memLp_id_gaussianReal' 2 (by simp)).comp_measurePreserving
    (measurePreserving_eval (fun _ : σ => gaussianReal 0 1) k)

theorem mean_linear_noise (a : σ → ℝ) :
    (∫ z, ∑ k, a k * z k ∂noise σ) = 0 := by
  have : IsProbabilityMeasure (noise σ) := by unfold noise; infer_instance
  rw [integral_finsetSum _ (fun k _ =>
    ((noise_memLp k).integrable (by norm_num)).const_mul (a k))]
  refine sum_eq_zero fun k _ => ?_
  have h : (∫ z, z k ∂noise σ) = 0 :=
    (integral_comp_eval (μ := fun _ : σ => gaussianReal 0 1) (i := k)
      (f := id) measurable_id.aestronglyMeasurable).trans integral_id_gaussianReal
  rw [integral_const_mul, h, mul_zero]

theorem covariance_linear_noise (a b : σ → ℝ) :
    covariance (fun z => ∑ k, a k * z k) (fun z => ∑ k, b k * z k) (noise σ) =
      ∑ k, a k * b k := by
  have : IsProbabilityMeasure (noise σ) := by unfold noise; infer_instance
  have hm (c : σ → ℝ) (k : σ) : MemLp (fun z => c k * z k) 2 (noise σ) :=
    (noise_memLp k).const_mul _
  rw [covariance_fun_sum_left (hm a)
    (memLp_finsetSum univ fun k _ => hm b k)]
  refine sum_congr rfl fun k _ => ?_
  rw [covariance_fun_sum_right (hm b) (hm a k), sum_eq_single k]
  · rw [covariance_const_mul_left, covariance_const_mul_right,
      covariance_self (noise_memLp k).aemeasurable]
    have hp := measurePreserving_eval (fun _ : σ => gaussianReal 0 1) k
    have hv := variance_map (X := id) aemeasurable_id hp.aemeasurable
    rw [hp.map_eq, variance_id_gaussianReal, NNReal.coe_one] at hv
    exact congrArg (a k * ·) (by rw [show variance (fun z => z k) (noise σ) = 1 from hv.symm,
      mul_one])
  · intro j _ hj
    have hi := iIndepFun_pi (μ := fun _ : σ => gaussianReal 0 1)
      (X := fun _ => id) (fun _ => aemeasurable_id)
    have hkj : IndepFun (Function.eval k) (Function.eval j) (noise σ) :=
      hi.indepFun (Ne.symm hj)
    rw [covariance_const_mul_left, covariance_const_mul_right]
    exact (congrArg (fun t => a k * (b j * t))
      (hkj.covariance_eq_zero (noise_memLp k) (noise_memLp j))).trans (by simp)
  · simp

variable {ι κ I R : Type*} [Fintype ι] [Fintype R] [DecidableEq R]

theorem mean_comparisonGaussian (M : ℕ) (A : I → Coordinate ι κ) (s : I → R) (i : I) :
    (∫ z, comparisonGaussian M A s z i ∂noise (comparisonIndex ι R M)) = 0 :=
  mean_linear_noise (comparisonRow M A s i)

theorem covariance_comparisonGaussian (M : ℕ) (A : I → Coordinate ι κ) (s : I → R) (i j : I) :
    covariance (fun z => comparisonGaussian M A s z i)
      (fun z => comparisonGaussian M A s z j) (noise (comparisonIndex ι R M)) =
      if s i = s j then Coordinate.comparison M (A i) (A j) else 0 :=
  (covariance_linear_noise (comparisonRow M A s i) (comparisonRow M A s j)).trans
    (comparisonRow_inner M A s i j)

variable [Fintype I]

theorem comparisonForm_sum_sq (M : ℕ) (A : I → Coordinate ι κ) (s : I → R) (b : I → ℝ) :
    replicateForm s b (fun i j => Coordinate.comparison M (A i) (A j)) =
      ∑ p, (∑ i, b i * comparisonRow M A s i p) ^ 2 := by
  simp only [replicateForm, sq, sum_mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm (γ := comparisonIndex ι R M)]
  refine sum_congr rfl fun j _ => ?_
  have h := congrArg (fun t => b i * (b j * t)) (comparisonRow_inner M A s i j).symm
  simp only [mul_sum] at h
  refine Eq.trans ?_ (h.trans ?_)
  · split <;> simp
  · exact sum_congr rfl fun p _ => by ring

theorem comparisonForm_nonneg (M : ℕ) (A : I → Coordinate ι κ) (s : I → R) (b : I → ℝ) :
    0 ≤ replicateForm s b (fun i j => Coordinate.comparison M (A i) (A j)) := by
  rw [comparisonForm_sum_sq]
  exact sum_nonneg fun _ _ => sq_nonneg _

/-- The joint Gaussian law characterized by its one-dimensional projections. -/
theorem comparisonGaussian_law (M : ℕ) (A : I → Coordinate ι κ) (s : I → R) (b : I → ℝ) :
    (noise (comparisonIndex ι R M)).map (fun z => ∑ i, b i * comparisonGaussian M A s z i) =
      gaussianReal 0 (replicateForm s b
        (fun i j => Coordinate.comparison M (A i) (A j))).toNNReal := by
  rw [comparisonForm_sum_sq, ← linear_noise_law]
  congr 1
  funext z
  simp only [comparisonGaussian, mul_sum, sum_mul, mul_assoc]
  rw [sum_comm]

end GraphClustering.Cycle
end
