module

public import CycleDiag
public import CycleCount

/-! The ordered block data for one residual Wick diagram. The advance
function is common to all diagrams. Only the chosen origins of the traces
are charged against their normalizing factors. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset
namespace GraphClustering.Cycle.Diag

variable {τ : Type*} [Fintype τ] [DecidableEq τ] {M p r : ℕ}

abbrev Advance := ∀ {m : ℕ}, [NeZero m] → Slot m → ℕ → Slot m
abbrev Blocks (d : τ → ℕ) := Σ i, Fin (d i)
abbrev Origins (k : τ → Order M) := ∀ i, Slot (k i).val

def blockPos (step : Advance) {k : τ → Order M} {d : τ → ℕ}
    (start : Origins k) (len : Blocks d → ℕ) (b : Blocks d) (t : ℕ) : Pts k :=
  ⟨b.1, step (start b.1) ((∑ j ∈ Iio b.2, len ⟨b.1,j⟩) + t)⟩

structure BlockDiagram (step : Advance) (k : τ → Order M) (f : Pts k → Pts k) where
  d : τ → ℕ
  start : Origins k
  len : Blocks d → ℕ
  partner : Blocks d → Blocks d
  rev : Blocks d → Bool
  pos : ∀ b, 0 < len b
  total : ∀ i, (∑ j, len ⟨i,j⟩) = 2*(k i).val
  inv : Function.Involutive partner
  same : ∀ b, len (partner b) = len b
  fixed : (univ.filter fun b => partner b = b).card = R k f
  moved : (univ.filter fun b => partner b ≠ b).card = 2*P k f
  cover : ∀ a : Pts k, ∃ b t, t < len b ∧ blockPos step start len b t = a
  act : ∀ b t, t < len b → f (blockPos step start len b t) =
    blockPos step start len (partner b) (if rev b then len b - 1 - t else t)

end GraphClustering.Cycle.Diag
end
