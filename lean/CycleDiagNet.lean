module

public import CycleDiagNetFactor
public import CycleDiagComponents
public import CycleDiagComponentsBound

/-! Appendix P. Factor a network of one index type into alternating
chains, estimate the contractions and charge their cost back to the
original slots. The representatives need not follow the orientation
chosen when traversing the components. -/

@[expose] public section
noncomputable section
namespace GraphClustering.Cycle.Diag
open Finset Matrix

variable {α τ ι : Type*} [Fintype α] [Fintype ι] [DecidableEq α] [DecidableEq ι]
  {D L : ℝ}

/-- A matched pair of slots contributes a matrix and an unmatched end
contributes a vector. Every unbroken mean pair retains its exact
quadratic form in the bound. -/
theorem netSum_bound (t : α → τ) {m f : α → α} (R : Finset α)
    (H : τ → Matrix ι ι ℝ) (X : τ → ι → ℝ)
    (hmi : Function.Involutive m) (hfi : Function.Involutive f)
    (hm : ∀ a, t (m a) = t a) (hf : ∀ a, f a ≠ a → t (f a) ≠ t a)
    (hR : ∀ a, a ∈ R ↔ m a ∉ R) (hn : 0 < Fintype.card ι)
    (hD : 1 ≤ D) (hL : 1 ≤ L)
    (hH : ∀ i, (H i).IsSymm) (h2 : ∀ i, ((H i)^2).trace = Fintype.card ι)
    (h4 : ∀ i, ((H i)^4).trace ≤ D * Fintype.card ι)
    (hX : ∀ i, Real.sqrt ((H i *ᵥ X i) ⬝ᵥ (H i *ᵥ X i)) ≤ D * L) :
    |netSum t m f R H X| ≤ ∏ a, slotCost t m f H X D L a := by
  have hnfix (a : α) : m a ≠ a := by
    intro h
    have hr := hR a
    rw [h] at hr
    by_cases ha : a ∈ R
    · exact (hr.mp ha) ha
    · exact ha (hr.mpr ha)
  obtain ⟨p⟩ := pieces_exist hmi hnfix hfi
  exact netSum_le_of_components t R H X p hmi hfi hm hR hH _
    (fun c => component_bound p t H X c hmi hfi hm hf hn hD hL hH h2 h4 hX)

end GraphClustering.Cycle.Diag
end

