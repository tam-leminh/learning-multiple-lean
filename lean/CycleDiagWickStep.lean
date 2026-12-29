module

public import CycleDiagWickPair

/-! Both counts have the same recursion. Separate off the colour of the
first active slot, choose its partner, and keep the other colours fixed. -/

@[expose] public section
open Finset
open scoped Classical
namespace GraphClustering.Cycle.Diag
noncomputable section

variable {α τ β : Type*} [DecidableEq α] [DecidableEq τ] [DecidableEq β]
  {D : Finset α} {x y : α}

def mates (t : α → τ) (w : α → β) (D : Finset α) (x : α) : Finset α :=
  D.filter (fun y => w y = w x ∧ t y ≠ t x)

theorem wickPairs_step [Fintype α] (t : α → τ) (w : α → β) (hx : x ∈ D) :
    (wickPairs t w D).card =
      ∑ y ∈ mates t w D x, (wickPairs t w ((D.erase x).erase y)).card := by
  have h : ∀ f ∈ wickPairs t w D, f x ∈ mates t w D x := by
    intro f hf
    have hp := mem_wickPairs.mp hf
    exact mem_filter.mpr ⟨hp.image_mem hx, hp.2.2.2 x, hp.2.2.1 x hx⟩
  rw [card_eq_sum_card_fiberwise (f := fun f => f x) (t := mates t w D x) (fun _ hf => h _ hf)]
  refine sum_congr rfl fun y hy => ?_
  obtain ⟨hy, hw, ht⟩ := mem_filter.mp hy
  exact wickPairs_fiber hx hy ht hw

variable [Fintype τ] [Fintype β]

def colourFactor (t : α → τ) (w : α → β) (D : Finset α) (b : β) : ℕ :=
  Multi.crossCount (Multi.degree t (D.filter (fun a => w a = b)))

omit [Fintype β] in
private theorem partner_factor (t : α → τ) (w : α → β) (hx : x ∈ D)
    (hy : y ∈ mates t w D x) :
    colourFactor t w ((D.erase x).erase y) (w x) =
      Multi.crossCount (Multi.lower (Multi.lower
        (Multi.degree t (D.filter (fun a => w a = w x))) (t x)) (t y)) := by
  obtain ⟨hy, hw, ht⟩ := mem_filter.mp hy
  have hn : y ≠ x := fun e => ht (congrArg t e)
  have hx' : x ∈ D.filter (fun a => w a = w x) := mem_filter.mpr ⟨hx, rfl⟩
  have hy' : y ∈ (D.filter (fun a => w a = w x)).erase x :=
    mem_erase.mpr ⟨hn, mem_filter.mpr ⟨hy, hw⟩⟩
  rw [colourFactor, filter_erase, filter_erase, Multi.degree_erase t hy',
    Multi.degree_erase t hx']

omit [Fintype β] in
theorem colourFactor_step (t : α → τ) (w : α → β) (hx : x ∈ D) :
    colourFactor t w D (w x) =
      ∑ y ∈ mates t w D x, colourFactor t w ((D.erase x).erase y) (w x) := by
  let S := D.filter (fun a => w a = w x)
  have hpos : 0 < Multi.degree t S (t x) :=
    card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_filter.mpr ⟨hx,rfl⟩,rfl⟩⟩
  have hrow : ∀ y ∈ mates t w D x, t y ∈ univ.erase (t x) := by
    intro y hy
    exact mem_erase.mpr ⟨(mem_filter.mp hy).2.2, mem_univ _⟩
  rw [colourFactor, Multi.crossCount_step _ _ hpos, ← sum_fiberwise_of_maps_to hrow]
  refine sum_congr rfl fun j hj => ?_
  have hj' := (mem_erase.mp hj).1
  have hc : Multi.degree t S j = ((mates t w D x).filter (fun y => t y = j)).card := by
    unfold Multi.degree
    congr 1
    ext y
    by_cases h : t y = j <;> simp [mates, S, h, hj']
  let m := Multi.crossCount (Multi.lower (Multi.lower (Multi.degree t S) (t x)) j)
  calc
    _ = ∑ _ ∈ (mates t w D x).filter (fun y => t y = j), m := by
      rw [hc, sum_const, smul_eq_mul]
    _ = _ := by
      refine sum_congr rfl fun y hy => ?_
      obtain ⟨hy, hj⟩ := mem_filter.mp hy
      rw [partner_factor t w hx hy, hj]

private theorem other_colours (t : α → τ) (w : α → β) (hy : w y = w x) :
    (∏ b ∈ univ.erase (w x), colourFactor t w ((D.erase x).erase y) b) =
      ∏ b ∈ univ.erase (w x), colourFactor t w D b := by
  refine prod_congr rfl fun b hb => ?_
  have hb' := Ne.symm (mem_erase.mp hb).1
  have hx' : x ∉ D.filter (fun a => w a = b) := by simp [hb']
  have hy' : y ∉ D.filter (fun a => w a = b) := by simp [hy, hb']
  rw [colourFactor, filter_erase, filter_erase, erase_eq_of_notMem hx', erase_eq_of_notMem hy']
  rfl

theorem colourProduct_step (t : α → τ) (w : α → β) (hx : x ∈ D) :
    (∏ b, colourFactor t w D b) =
      ∑ y ∈ mates t w D x, ∏ b, colourFactor t w ((D.erase x).erase y) b := by
  rw [← mul_prod_erase _ _ (mem_univ (w x)), colourFactor_step t w hx, sum_mul]
  refine sum_congr rfl fun y hy => ?_
  rw [← mul_prod_erase _ _ (mem_univ (w x)), other_colours t w (mem_filter.mp hy).2.1]

end
end GraphClustering.Cycle.Diag
