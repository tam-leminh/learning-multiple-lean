module

public import BrownianPrefixes

/-! Equality in law for the entire prefix vector and linear forms of its Gaussian comparison. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Cycle GraphClustering.Cycle.Multi GraphClustering.Coupling
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.GaussianPath

variable {I : Type} [Fintype I]
variable {m n M : ℕ} {κ : Type} {order : I → ℕ}
variable {A : I × Fin m → Coordinate (Fin n) κ}


def compare (M : ℕ) (A : I × Fin m → Coordinate (Fin n) κ)
    (z : comparisonIndex (Fin n) (Fin m) M → ℝ) (i : I) :=
  ∑ r : Fin m, comparisonGaussian M A Prod.snd z (i,r)

omit [Fintype I] in
theorem compare_meas (M : ℕ) (A : I × Fin m → Coordinate (Fin n) κ) :
    Measurable (compare M A) :=
  Measurable.of_eval fun i => measurable_fun_sum _ fun r _ =>
    (measurable_pi_apply (i,r)).comp (measurable_comparisonGaussian M A Prod.snd)

theorem Prefix.law [NeZero n] (h : Prefix M A order) :
    HasLaw (compare M A) (grid (fun i => time m (order i)))
      (noise (comparisonIndex (Fin n) (Fin m) M)) := by
  let _ : IsProbabilityMeasure (noise (comparisonIndex (Fin n) (Fin m) M)) := by
    unfold noise; infer_instance
  refine ⟨(compare_meas M A).aemeasurable,proj_ext ?_⟩
  intro b
  rw [grid_form,Measure.map_map (form_meas b) (compare_meas M A),← h.variance b]
  have he : form b ∘ compare M A = fun z =>
      ∑ x : I × Fin m, b x.1 * comparisonGaussian M A Prod.snd z x := by
    funext z
    simp only [Function.comp_apply,form,compare,Fintype.sum_prod_type,mul_sum]
  rw [he]
  exact comparisonGaussian_law M A Prod.snd (fun x => b x.1)

theorem Prefix.same_grid [NeZero n] (h : Prefix M A order)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hw : IsPreBrownianReal W P) :
    (noise (comparisonIndex (Fin n) (Fin m) M)).map (compare M A) =
      P.map (fun ω i => W (time m (order i)) ω) :=
  h.law.map_eq.trans (brownian_grid hw (fun i => time m (order i))).map_eq.symm

end GraphClustering.GaussianPath
end
