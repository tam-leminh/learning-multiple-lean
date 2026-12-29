module

public import CycleMeanResidual

/-! Products of independent noise replicates. Correlated score coordinates
may use the same replicate. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Matrix Finset
namespace GraphClustering.Cycle
noncomputable section

variable {Ω R I : Type*} [MeasurableSpace Ω] [Fintype R] [DecidableEq R]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem covariance_replicates {f g : Ω → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (r t : R) :
    covariance (fun z => f (z r)) (fun z => g (z t)) (Measure.pi fun _ : R => μ) =
      if r = t then covariance f g μ else 0 := by
  let p := fun _ : R => μ
  have hp (r : R) := measurePreserving_eval p r
  split_ifs with h
  · subst t
    have hf' : AEStronglyMeasurable f ((Measure.pi p).map (Function.eval r)) := by
      rw [(hp r).map_eq]
      exact hf.aestronglyMeasurable
    have hg' : AEStronglyMeasurable g ((Measure.pi p).map (Function.eval r)) := by
      rw [(hp r).map_eq]
      exact hg.aestronglyMeasurable
    exact (covariance_map_fun hf' hg' (hp r).aemeasurable).symm.trans
      (by rw [(hp r).map_eq])
  · have hi := iIndepFun_pi (μ := p) (X := fun _ => id) (fun _ => aemeasurable_id)
    have hrt : IndepFun (Function.eval r) (Function.eval t) (Measure.pi p) :=
      hi.indepFun h
    have hfg := hrt.comp₀ (φ := f) (ψ := g) (hp r).aemeasurable (hp t).aemeasurable
      (by rw [(hp r).map_eq]; exact hf.aemeasurable)
      (by rw [(hp t).map_eq]; exact hg.aemeasurable)
    exact hfg.covariance_eq_zero (hf.comp_measurePreserving (hp r))
      (hg.comp_measurePreserving (hp t))

variable [Fintype I]

/-- Quadratic form with zero entries between independent replicates. -/
def replicateForm (s : I → R) (b : I → ℝ) (C : I → I → ℝ) : ℝ :=
  ∑ i, ∑ j, if s i = s j then b i * (b j * C i j) else 0

theorem replicate_centered_sq {f : I → Ω → ℝ} (hf : ∀ i, MemLp (f i) 2 μ)
    (s : I → R) (b : I → ℝ) :
    (∫ z, |∑ i, b i * (f i (z (s i)) - ∫ x, f i x ∂μ)|^2 ∂Measure.pi (fun _ : R => μ)) =
      replicateForm s b (fun i j => covariance (f i) (f j) μ) := by
  let p := fun _ : R => μ
  let g (i : I) (z : R → Ω) := b i * f i (z (s i))
  have hg (i : I) : MemLp (g i) 2 (Measure.pi p) :=
    ((hf i).comp_measurePreserving (measurePreserving_eval p (s i))).const_mul (b i)
  have he : (∫ z, ∑ i, g i z ∂Measure.pi p) = ∑ i, b i * ∫ x, f i x ∂μ := by
    rw [integral_finsetSum _ (fun i _ => (hg i).integrable (by norm_num))]
    refine sum_congr rfl fun i _ => ?_
    unfold g
    rw [integral_const_mul]
    exact congrArg (b i * ·) (integral_comp_eval (μ := p) (i := s i)
      (hf i).aestronglyMeasurable)
  simp only [sq_abs, mul_sub, sum_sub_distrib, ← he]
  rw [← variance_eq_integral (memLp_finsetSum univ (fun i _ => hg i)).aemeasurable,
    variance_fun_sum hg, replicateForm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  unfold g
  rw [covariance_const_mul_left, covariance_const_mul_right, covariance_replicates (hf i) (hf j)]
  split <;> simp

end
end GraphClustering.Cycle
