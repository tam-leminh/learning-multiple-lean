module

public import PathWalkAuxIntegral
public import PathWalkBudget

/-! The expectation of a finite path polynomial equals the sum of
the graph averages of its terms, with the endpoint tables integrated out. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
namespace GraphClustering.Path.Walk

open Degree GraphClustering.Path.Basis Finset MeasureTheory

variable {n ℓ : ℕ} {δ R τ : ℝ} {η : Param ℓ} {Q : Fin ℓ → Measure ℝ}

theorem integrated [NeZero ℓ] [∀ i, IsProbabilityMeasure (Q i)]
    (hδ : 0 < δ) (hη : InBox δ R η) (ht : |τ| ≤ 1) (hn : 2*R^2/δ ≤ n)
    (hQ : ∀ j, ∀ᵐ b ∂Q j, b ∈ Set.Icc (0:ℝ) 2) : Integrated η τ Q n := by
  intro K L o a t H F hF
  have h (p : Family n L K) :=
    draw_integral (Q := Q) hδ hη ht hn (values η o a t F p)
      (fun x g => ((hF.measurable p x g).mul_const (indicator g p o a)).mul_const
        (∏ k, weight η x g (t k) (p k)))
      (fun x g _ => ((coeff_integrable hF hδ hη hQ p x g).1.mul_const
        (indicator g p o a)).mul_const (∏ k, weight η x g (t k) (p k)))
  unfold poly
  refine ⟨integrable_finsetSum _ fun p _ => (h p).1, ?_⟩
  rw [integral_finsetSum _ fun p _ => (h p).1]
  refine sum_congr rfl fun p _ => ?_
  rw [(h p).2]
  simp only [values, integral_mul_const, mu]

end GraphClustering.Path.Walk
end
