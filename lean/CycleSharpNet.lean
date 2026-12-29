module

public import CycleSharpNetCost
public import CycleSharpNetCount

/-! Appendix P, (70). Sharp bound for the row or column network.
The long-loop count comes from the very same decomposition used for
factoring the contraction. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
namespace GraphClustering.Cycle.Diag
open Finset Matrix
open scoped Classical

variable {α τ ι : Type*} [Fintype α] [Fintype ι] [DecidableEq α] [DecidableEq ι]
  {D L : ℝ}

theorem sharp_netSum_bound (t : α → τ) {m f : α → α} (R : Finset α)
    (H : τ → Matrix ι ι ℝ) (X : τ → ι → ℝ) (p : Pieces m f)
    (hmi : Function.Involutive m) (hfi : Function.Involutive f)
    (hm : ∀ a, t (m a) = t a) (hf : ∀ a, f a ≠ a → t (f a) ≠ t a)
    (hR : ∀ a, a ∈ R ↔ m a ∉ R) (hn : 0 < Fintype.card ι)
    (hD : 1 ≤ D) (hL : 1 ≤ L)
    (hH : ∀ i, (H i).IsSymm) (h2 : ∀ i, ((H i)^2).trace = Fintype.card ι)
    (h4 : ∀ i, ((H i)^4).trace ≤ D * Fintype.card ι)
    (hX : ∀ i, Real.sqrt ((H i *ᵥ X i) ⬝ᵥ (H i *ᵥ X i)) ≤ D * L) :
    |netSum t m f R H X| ≤ (Fintype.card ι : ℝ)^((p.longLoops:ℝ)/4) *
      ∏ a, sharpSlot t m f H X D L a := by
  have hn' : (0:ℝ) < Fintype.card ι := by exact_mod_cast hn
  have hex : (Fintype.card ι : ℝ)^((p.longLoops:ℝ)/4) =
      ∏ c, if p.long c ∧ p.loop c = true then (Fintype.card ι : ℝ)^((1:ℝ)/4) else 1 := by
    rw [← prod_filter, prod_const, ← Real.rpow_mul_natCast hn'.le]
    unfold Pieces.longLoops
    congr 1
    ring
  rw [netSum_eq t R H X p hmi hfi hm hR hH, abs_prod, hex,
    p.prod_slots (sharpSlot t m f H X D L), ← prod_mul_distrib]
  refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun c _ => ?_
  exact ((sharp_component_bound p t H X c hm (p.loop_pos t hm hf c) hn hD hL hH h2 h4 hX).trans
    (sharpCost_mono_sq _ _ hn' hD)).trans_eq (sharpCost_eq_prod p t H X c D L hmi hfi hm hf hn)

end GraphClustering.Cycle.Diag
end
