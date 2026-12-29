module

public import CycleDiagExpansionCount

/-! Appendix P. Exact labelled diagram sums for arbitrary finite products of
centered scores and for powers of linear combinations of those scores. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
namespace GraphClustering.Cycle.Diag

open Finset MeasureTheory
open scoped Classical

variable {ι κ σ τ I : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] [Fintype I]

omit [DecidableEq τ] in
theorem integrable_centeredScore_prod [Nonempty ι] [Nonempty κ]
    (M : ℕ) (mix : Bool) (A : τ → Coordinate ι κ) (s : τ → σ) :
    Integrable (fun z => ∏ i, Multi.centeredScore M (A i) mix (z (s i)))
      (Measure.pi (fun _ : σ => noise (ι × κ))) := by
  let T := Multi.ScoreChoice (ι × κ) M mix
  let a (i : τ) := Multi.scoreAtom M (A i) mix (s i) 1
  have he (z : σ → ι × κ → ℝ) :
      (∏ i, Multi.centeredScore M (A i) mix (z (s i))) =
        ∑ t : τ → T, ∏ i, (a i (t i)).eval z := by
    rw [← Fintype.prod_sum (κ := fun _ : τ => T) (fun i t => (a i t).eval z)]
    refine prod_congr rfl fun i _ => ?_
    exact (one_mul _).symm.trans (Multi.scoreAtom_sum M (A i) mix (s i) 1 z)
  simp only [he]
  exact integrable_finsetSum _ fun t _ => Multi.integrable_atoms (fun i => a i (t i))

/-- Each trace has its own coordinate and Gaussian replicate. Only
distinct traces sharing a replicate may pair their noise positions. -/
theorem integral_centeredScore_prod [Nonempty ι] [Nonempty κ]
    (M : ℕ) (mix : Bool) (A : τ → Coordinate ι κ) (s : τ → σ) :
    (∫ z, ∏ i, Multi.centeredScore M (A i) mix (z (s i))
      ∂Measure.pi (fun _ : σ => noise (ι × κ))) =
      total M mix A s (fun _ _ => True) := by
  have he (i : τ) (z : σ → ι × κ → ℝ) :
      Multi.centeredScore M (A i) mix (z (s i)) =
        ∑ t, (Multi.scoreAtom M (A i) mix (s i) 1 t).eval z := by
    rw [← Multi.scoreAtom_sum, one_mul]
  rw [Multi.integral_expansion (T := fun _ : τ => Multi.ScoreChoice (ι × κ) M mix)
    (fun i => Multi.scoreAtom M (A i) mix (s i) 1)
    (fun i z => Multi.centeredScore M (A i) mix (z (s i))) he]
  simpa only [prod_const_one, one_mul] using
    Expansion.contraction_sum M mix A s (fun _ => 1)

/-- The weighted Wick sum separates into a label choice on each trace
and the corresponding labelled diagrams. This identity is purely finite. -/
theorem wickSum_total (h M : ℕ) (A : I → Coordinate ι κ) (s : I → σ)
    (b : I → ℝ) (mix : Bool) :
    Multi.wickSum h M A s b mix =
      ∑ labels : Fin h → I, (∏ i, b (labels i)) *
        total M mix (A ∘ labels) (s ∘ labels) (fun _ _ => True) := by
  let e : (Fin h → Multi.JointChoice (ι × κ) M (fun _ : I => mix)) ≃
      (Fin h → I) × (Fin h → Multi.ScoreChoice (ι × κ) M mix) :=
    { toFun u := (fun i => (u i).1, fun i => (u i).2)
      invFun u := fun i => ⟨u.1 i,u.2 i⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  rw [Multi.wickSum, ← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  exact sum_congr rfl fun labels _ =>
    Expansion.contraction_sum M mix (A ∘ labels) (s ∘ labels) (b ∘ labels)

end GraphClustering.Cycle.Diag
end
