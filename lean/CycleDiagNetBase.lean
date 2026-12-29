module

public import CycleFactor
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Appendix P. One of the two index types in a contraction of a Wick
diagram. The sum uses one matrix per pair selected by the representatives
R and one free vector for each position left unmatched by f. -/

@[expose] public section
noncomputable section
namespace GraphClustering.Cycle.Diag
open Finset

variable {α τ ι : Type*} [Fintype α] [Fintype ι] [DecidableEq α] [DecidableEq ι]

def netSum (t : α → τ) (m f : α → α) (R : Finset α)
    (H : τ → Matrix ι ι ℝ) (X : τ → ι → ℝ) : ℝ :=
  ∑ x : α → ι, if ∀ a, x (f a) = x a then
    (∏ a ∈ R, H (t a) (x a) (x (m a))) *
      ∏ a, (if f a = a then X (t a) (x a) else 1)
    else 0

end GraphClustering.Cycle.Diag
end

