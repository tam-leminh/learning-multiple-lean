module

public import PathWalkDeltaResult
public import PathWalkMatrix

/-! The deletion of a block in the comparison sampler gives a finite
sum of normalized walk polynomials, one per endpoint mask. -/

@[expose] public section
noncomputable section
namespace GraphClustering.Path.Walk
open Degree Finset
open scoped Classical

variable {j n ℓ D L : ℕ} [NeZero ℓ]

theorem element_sub_erased (opened : Bool) (η : Param ℓ) (t₀ : ℝ)
    (r : Basis.Word (j+1) D L) (i : Fin n) (d : Fin n → Basis.Draw n ℓ)
    (hg : Upper (Basis.drawGraph d)) :
    Basis.element opened η t₀ r (Basis.sampler d) - Basis.erasedElement opened η t₀ r i d =
      (∑ a, poly η (some i) a (fun _ => t₀) (fun p => delta opened r p i a) d) / n := by
  rw [element_expansion opened η t₀ r d hg, erasedElement_expansion opened η t₀ r i d hg,
    ← sub_div, ← sum_sub_distrib]
  apply congrArg (· / (n : ℝ))
  unfold poly
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [← sub_mul, delta_sum opened r p i (lbl d) (Basis.drawGraph d) (auxAt d) hg, sum_mul]
  rfl

end GraphClustering.Path.Walk
end
