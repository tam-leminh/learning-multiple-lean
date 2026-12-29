module

public import CycleMeanTrace

/-! The coefficient of a labelled cycle, before Hermite correction. -/

@[expose] public section
noncomputable section
open Matrix
namespace GraphClustering.Cycle

variable {ι κ : Type*} {k : ℕ} [NeZero k] [DecidableEq κ]

/-- Each pair at the same index contributes an entry of H, and consecutive
indices share a column across the intervening identity factor. -/
def slotWeight (H : Matrix ι ι ℝ) (w : Fin k × Bool → ι × κ) : ℝ :=
  ∏ i, H (w (i,false)).1 (w (i,true)).1 *
    (if (w (i,true)).2 = (w (i+1,false)).2 then (1:ℝ) else 0)

end GraphClustering.Cycle
end
