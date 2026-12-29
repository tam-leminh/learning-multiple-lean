module

public import CycleDiagExpansion
public import CycleDiagRemovePair
public import CycleMultiTwo

/-! At two traces, subtracting the complete-pair contribution leaves
precisely the incomplete permutations of the unshifted noise calculation. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
namespace GraphClustering.Cycle.Diag

open MeasureTheory Finset
open scoped Classical

variable {ι κ σ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

private theorem two_unbroken {M : ℕ} {k : Bool → Order M} {f : Pts k → Pts k}
    {mix : Bool} (hv : Valid k mix f) (hr : ¬ Residual k f) :
    ∀ i, Unbroken f i := by
  obtain ⟨i,hi⟩ := not_forall.mp hr
  obtain ⟨j,hji,hj,_⟩ := unbroken_pair hv (show Unbroken f i from hi)
  intro u
  have hu : u = i ∨ u = j := by
    cases i <;> cases j <;> cases u <;> simp_all
  rcases hu with rfl | rfl
  · exact hi
  · exact hj

theorem total_two_partition (M : ℕ) (mix : Bool) (A : Bool → Coordinate ι κ) (s : Bool → σ) :
    total M mix A s (fun _ _ => True) =
      total M mix A s (fun k f => ∀ i, ¬ ∃ x c, Break k f c ⟨i,x⟩) +
      total M mix A s Residual := by
  rw [total,total,total,← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun f _ => ?_
  by_cases hv : Valid k mix f
  · by_cases hr : Residual k f
    · have hn : ¬ (∀ i, ¬ ∃ x c, Break k f c ⟨i,x⟩) := fun h => h false (hr false)
      simp only [hr,hn,and_true,and_false,ite_false,zero_add]
    · have hu : ∀ i, ¬ ∃ x c, Break k f c ⟨i,x⟩ := two_unbroken hv hr
      by_cases hs : Shared s f
      · rw [ite_eq_left ⟨hv,hs,trivial⟩, ite_eq_left ⟨hv,hs,hu⟩,
          ite_eq_right (fun h => hr h.2.2), add_zero]
      · simp [hs]
  · simp [hv]

variable [Nonempty ι] [Nonempty κ]

theorem pure_two_total (M : ℕ) (A B : Coordinate ι κ) :
    total M false (fun i : Bool => if i then Multi.zeroOffset B else Multi.zeroOffset A)
        (fun _ => ()) (fun _ _ => True) =
      Coordinate.comparison M A B +
        ∑ k ∈ Icc 3 M, incompleteTerm κ A.c B.c A.H B.H k := by
  have : IsProbabilityMeasure (noise (ι × κ)) := by unfold noise; infer_instance
  have hm (C : Coordinate ι κ) :
      AEMeasurable (fun z => weightedScore M C.c C.H (noiseMatrix z)) (noise (ι × κ)) := by
    simpa only [add_zero] using
      (memLp_weightedScore M C.c C.H (0 : Matrix ι κ ℝ)).aemeasurable
  have he := integral_comp_eval (μ := fun _ : Unit => noise (ι × κ)) (i := ())
    (f := fun z => weightedScore M A.c A.H (noiseMatrix z) *
      weightedScore M B.c B.H (noiseMatrix z)) ((hm A).mul (hm B)).aestronglyMeasurable
  have hp := integral_weightedScore_mul M A.c B.c A.H B.H (0 : Matrix ι κ ℝ) 0
  simp only [add_zero] at hp
  rw [← integral_centeredScore_prod]
  simp only [Fintype.prod_bool, Multi.centeredScore, Bool.false_eq_true, ite_false,
    ite_true, sub_zero, Multi.zeroOffset_centered]
  rw [Coordinate.comparison, ← rawPair_noise_sum κ M A.c B.c A.H B.symm, ← hp, ← he]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ => mul_comm _ _)

/-- The complete two-trace comparison cancels exactly. The remaining
sum runs over precisely those diagrams with a break on each trace. -/
theorem incomplete_eq (M : ℕ) (A B : Coordinate ι κ) :
    (∑ k ∈ Icc 3 M, incompleteTerm κ A.c B.c A.H B.H k) =
      total M false (fun i : Bool => if i then Multi.zeroOffset B else Multi.zeroOffset A)
        (fun _ => ()) Residual := by
  have h := pure_two_total M A B
  rw [total_two_partition, removed_pair, ite_eq_left rfl] at h
  exact add_left_cancel (a := Coordinate.comparison M A B) h.symm

end GraphClustering.Cycle.Diag
end
