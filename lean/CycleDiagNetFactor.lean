module

public import CycleDiagNetProduct
public import CycleDiagNetCost

/-! Appendix P. Exact factorization of the sum over all labels of one
index type. The two endpoint labels of a loop coincide. No absolute
values are taken before summing each connected component. -/

@[expose] public section
noncomputable section
namespace GraphClustering.Cycle.Diag
open Finset Matrix
open scoped Classical

variable {α τ ι : Type*} [Fintype α] [Fintype ι] [DecidableEq α] [DecidableEq ι]

theorem netSum_eq (t : α → τ) {m f : α → α} (R : Finset α)
    (H : τ → Matrix ι ι ℝ) (X : τ → ι → ℝ) (p : Pieces m f)
    (hm : Function.Involutive m) (hf : Function.Involutive f)
    (ht : ∀ a, t (m a) = t a) (hR : ∀ a, a ∈ R ↔ m a ∉ R)
    (hH : ∀ i, (H i).IsSymm) :
    netSum t m f R H X = ∏ c, component p t H X c := by
  unfold netSum component contract
  rw [Fintype.prod_sum]
  symm
  refine Fintype.sum_of_injective p.place p.place_injective _ _ ?_ ?_
  · intro x hx
    refine ite_eq_right ?_
    exact fun h => hx ⟨p.readLabels x,p.place_read x h⟩
  intro y
  rw [prod_mul_distrib, p.prod_representatives t R H hm ht hR hH y,
    p.prod_endpoints hf t X y]
  by_cases h : ∀ a, p.place y (f a) = p.place y a
  · rw [ite_eq_left h, mul_comm]
    refine congrArg (fun a => _ * a) (prod_congr rfl fun c _ => ?_)
    cases hc : p.loop c with
    | false => rfl
    | true => simp only [ite_true, (p.place_iff hf y).mp h c hc]
  rw [ite_eq_right h]
  obtain ⟨c,hc⟩ := not_forall.mp (mt (p.place_iff hf y).mpr h)
  obtain ⟨hloop,he⟩ := not_imp.mp hc
  exact mul_eq_zero_of_left (prod_eq_zero (mem_univ c)
    (by rw [ite_eq_left hloop,ite_eq_right he])) _

theorem netSum_le_of_components (t : α → τ) {m f : α → α} (R : Finset α)
    (H : τ → Matrix ι ι ℝ) (X : τ → ι → ℝ) (p : Pieces m f)
    (hm : Function.Involutive m) (hf : Function.Involutive f)
    (ht : ∀ a, t (m a) = t a) (hR : ∀ a, a ∈ R ↔ m a ∉ R)
    (hH : ∀ i, (H i).IsSymm) (W : α → ℝ)
    (hw : ∀ c, |component p t H X c| ≤ ∏ i : Fin (p.len c+1),
      (W (p.slots ⟨c,i,false⟩) * W (p.slots ⟨c,i,true⟩))) :
    |netSum t m f R H X| ≤ ∏ a, W a := by
  rw [netSum_eq t R H X p hm hf ht hR hH,abs_prod,p.prod_slots W]
  exact prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun c _ => hw c)

end GraphClustering.Cycle.Diag
end

