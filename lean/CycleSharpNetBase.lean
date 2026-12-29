module

public import CycleDiagNet

/-! Appendix P. On broken components each moved slot pays one eighth
of a dimension power. Each fixed endpoint pays the opposite power.
Long loops require one additional quarter power per component. -/

@[expose] public section
noncomputable section
namespace GraphClustering.Cycle.Diag
open Finset Matrix

variable {α τ ι : Type*} [Fintype ι]

def sharpSlot [DecidableEq α] (t : α → τ) (m f : α → α)
    (H : τ → Matrix ι ι ℝ) (X : τ → ι → ℝ) (D L : ℝ) (a : α) : ℝ :=
  if f (m a) ≠ m (f a) then
    if f a = a then D * L * (Fintype.card ι : ℝ)^(-(1:ℝ)/8)
    else D * (Fintype.card ι : ℝ)^((1:ℝ)/8)
  else if f a = a then |X (t a) ⬝ᵥ (H (t a) *ᵥ X (t a))|^((1:ℝ)/2)
    else (Fintype.card ι : ℝ)^((1:ℝ)/4)

open scoped Classical in
def Pieces.longLoops {m f : α → α} (p : Pieces m f) : ℕ :=
  (univ.filter fun c => p.long c ∧ p.loop c = true).card

end GraphClustering.Cycle.Diag
end
