module

public import CycleDiagBlock
public import CycleDiagEncodeCount

/-! Lean Lemma 22, Appendix P, Step 3. Weighted count for all labelled
residual diagrams on a fixed set of traces. This also covers the
empty trace set and the zeroth power conventions. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
open Finset
open scoped Classical
namespace GraphClustering.Cycle.Diag

/-- The placement of an origin on every cyclic trace cancels its
normalization. The remaining polynomial cost is one partner choice
per pair of noise strings, and a binomial count of p+r lengths. -/
theorem residual_count {τ : Type*} [Fintype τ] [DecidableEq τ] (M : ℕ)
    (mix : Bool) (p r : ℕ) :
    (∑ k : τ → Order M, ∑ f : Pts k → Pts k,
      if Valid k mix f ∧ Residual k f ∧ P k f = p ∧ R k f = r then
        ∏ i, 1 / (2 * ((k i).val : ℝ)) else 0) ≤
      encodeConstant^p * (p:ℝ)^p * ((2*Fintype.card τ*M).choose (p+r) : ℝ) := by
  refine residual_count_of_blocks M mix p r (@advance) ?_
  intro k f hk hr
  exact ⟨block_diagram hk hr, (block_counts hk hr).2.1⟩

end GraphClustering.Cycle.Diag
