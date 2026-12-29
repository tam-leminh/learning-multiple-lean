module

public import CycleEigenTV
public import Mathlib.Probability.Independence.Integration

/-! Appendix P, Step 5. Under the product law of all entries, a pair
of unshifted scores has exactly zero covariance on different replicates.
For a shared replicate the only discrepancy from (56) is the finite sum
over incomplete noise matchings. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset

namespace GraphClustering.Cycle

variable {α R : Type*} [Fintype α] [Fintype R]

/-- Flattening the product of independent replicates into the single index
used for Gaussian integration by parts preserves the noise law. -/
theorem noise_uncurry (R α : Type*) [Fintype R] [Fintype α] :
    MeasurePreserving (fun z : R → α → ℝ => Function.uncurry z)
      (Measure.pi (fun _ : R => noise α)) (noise (R × α)) := by
  have : IsProbabilityMeasure (noise α) := by unfold noise; infer_instance
  have hm : Measurable (fun z : R → α → ℝ => Function.uncurry z) :=
    Measurable.of_eval fun p => (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have he : (fun z : R → α → ℝ => Function.uncurry z) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun r => Set.univ.pi fun i => s (r,i)) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_univ_pi, Prod.forall, Function.uncurry_apply_pair]
  rw [he, Measure.pi_pi, Fintype.prod_prod_type]
  exact prod_congr rfl fun r _ => Measure.pi_pi _ _

variable [DecidableEq R]

theorem noise_pair_replicates {f g : (α → ℝ) → ℝ} (hf : Measurable f) (hg : Measurable g)
    (r t : R) :
    (∫ z, f (fun i => z (r,i)) * g (fun i => z (t,i)) ∂noise (R × α)) =
      if r = t then ∫ z, f z * g z ∂noise α
      else (∫ z, f z ∂noise α) * (∫ z, g z ∂noise α) := by
  have : IsProbabilityMeasure (noise α) := by unfold noise; infer_instance
  let p := fun _ : R => noise α
  have h := noise_uncurry R α
  have hf' : Measurable (fun z : R × α → ℝ => f (fun i => z (r,i))) :=
    hf.comp (Measurable.of_eval fun i => measurable_pi_apply _)
  have hg' : Measurable (fun z : R × α → ℝ => g (fun i => z (t,i))) :=
    hg.comp (Measurable.of_eval fun i => measurable_pi_apply _)
  have hfg' : Measurable (fun z : R × α → ℝ =>
      f (fun i => z (r,i)) * g (fun i => z (t,i))) := hf'.mul hg'
  rw [← h.map_eq, integral_map h.aemeasurable hfg'.aestronglyMeasurable]
  change (∫ z, f (z r) * g (z t) ∂Measure.pi p) = _
  split_ifs with hrt
  · subst t
    exact integral_comp_eval (μ := p) (i := r) (f := fun z => f z * g z)
      (hf.mul hg).aestronglyMeasurable
  · have hi := iIndepFun_pi (μ := p) (X := fun _ => id) (fun _ => aemeasurable_id)
    have he : IndepFun (Function.eval r) (Function.eval t) (Measure.pi p) :=
      hi.indepFun hrt
    have hfg : IndepFun (fun z => f (z r)) (fun z => g (z t)) (Measure.pi p) :=
      he.comp hf hg
    rw [hfg.integral_fun_mul_eq_mul_integral
      (hf.comp (measurable_pi_apply r)).aestronglyMeasurable
      (hg.comp (measurable_pi_apply t)).aestronglyMeasurable,
      integral_comp_eval (μ := p) (i := r) hf.aestronglyMeasurable,
      integral_comp_eval (μ := p) (i := t) hg.aestronglyMeasurable]

variable {ι κ I : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [Nonempty ι] [Nonempty κ]

theorem mean_pure_score (M : ℕ) (A : Coordinate ι κ) :
    (∫ z, weightedScore M A.c A.H (noiseMatrix z) ∂noise (ι × κ)) = 0 := by
  have h := integral_weightedScore M A.c A.H (le_refl (0:ℝ)) A.X A.U
  simp only [shift, mul_zero, Real.sqrt_zero, zero_smul, add_zero, signal, zero_mul] at h
  rw [h, weightedMean]
  refine sum_eq_zero fun k hk => ?_
  have hk' : 0 < k := lt_of_lt_of_le (by decide : 0 < 3) (mem_Icc.mp hk).1
  rw [zero_pow hk'.ne', mul_zero]

variable [DecidableEq κ]

theorem pureScore_moment_error (M : ℕ) (A : I → Coordinate ι κ) (s : I → R) (i j : I) :
    (∫ z, pureScore M A s z i * pureScore M A s z j ∂noise (R × ι × κ)) -
      (if s i = s j then Coordinate.comparison M (A i) (A j) else 0) =
    if s i = s j then
      ∑ k ∈ Icc 3 M, incompleteTerm κ (A i).c (A j).c (A i).H (A j).H k
    else 0 := by
  let f (u : I) (z : ι × κ → ℝ) := weightedScore M (A u).c (A u).H (noiseMatrix z)
  have hm (u : I) : Measurable (f u) :=
    (unshiftedScore_poly M (fun v => (A v).c) (fun v => (A v).H)
      (fun _ => Function.Embedding.refl (ι × κ)) u).diff.continuous.measurable
  change (∫ z, f i (fun a => z (s i,a)) * f j (fun a => z (s j,a)) ∂noise (R × ι × κ)) -
    _ = _
  rw [noise_pair_replicates (hm i) (hm j)]
  split_ifs with he
  · have h := integral_weightedScore_mul M (A i).c (A j).c (A i).H (A j).H
      (0 : Matrix ι κ ℝ) 0
    simp only [add_zero] at h
    unfold f
    rw [h, rawPair_noise_sum κ M (A i).c (A j).c (A i).H (A j).symm,
      Coordinate.comparison, add_sub_cancel_left]
  · unfold f
    rw [mean_pure_score M (A i), zero_mul, sub_zero]

end GraphClustering.Cycle
end
