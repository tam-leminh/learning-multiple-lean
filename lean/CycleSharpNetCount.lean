module

public import CycleSharpNetBase

/-! Each long path has two broken fixed endpoints and at least two
broken moved slots. Each long loop has at least six moved slots. -/

@[expose] public section
noncomputable section
namespace GraphClustering.Cycle.Diag.Pieces
open Finset
open scoped Classical

variable {α : Type*} {m f : α → α} (p : Pieces m f)

private theorem sum_slots [Fintype α] (W : α → ℕ) :
    (∑ a, W a) = ∑ c, ∑ i : Fin (p.len c + 1),
      (W (p.slots ⟨c,i,false⟩) + W (p.slots ⟨c,i,true⟩)) := by
  rw [← Equiv.sum_comp p.slots W, Fintype.sum_sigma]
  refine sum_congr rfl fun c _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool, add_comm]

private theorem path_count (d : ℕ) (hd : 0 < d) :
    (∑ i : Fin (d+1), ((if i = 0 then 1 else 0) + (if i = Fin.last d then 1 else 0))) ≤
      ∑ i : Fin (d+1), ((if i ≠ 0 then 1 else 0) + (if i ≠ Fin.last d then 1 else 0)) := by
  rw [sum_add_distrib, sum_add_distrib, Fin.sum_univ_succ,
    Fin.sum_univ_castSucc (fun i => if i = Fin.last d then 1 else 0),
    Fin.sum_univ_succ (fun i => if i ≠ 0 then 1 else 0),
    Fin.sum_univ_castSucc (fun i => if i ≠ Fin.last d then 1 else 0)]
  simp
  omega

variable [DecidableEq α]

private def fixedMark (m f : α → α) (a : α) : ℕ :=
  if f (m a) ≠ m (f a) ∧ f a = a then 1 else 0

private def movedMark (m f : α → α) (a : α) : ℕ :=
  if f (m a) ≠ m (f a) ∧ f a ≠ a then 1 else 0

private theorem component_count (hmi : Function.Involutive m) (hfi : Function.Involutive f)
    (c : p.C) :
    (∑ i : Fin (p.len c+1), (fixedMark m f (p.slots ⟨c,i,false⟩) +
      fixedMark m f (p.slots ⟨c,i,true⟩))) +
      6 * (if p.long c ∧ p.loop c = true then 1 else 0) ≤
    ∑ i : Fin (p.len c+1), (movedMark m f (p.slots ⟨c,i,false⟩) +
      movedMark m f (p.slots ⟨c,i,true⟩)) := by
  simp only [fixedMark, movedMark, ← p.long_iff_break hmi hfi]
  simp only [ne_eq, p.entry_fixed_iff hfi, p.exit_fixed_iff]
  by_cases h : p.long c
  · cases hl : p.loop c
    · have hd : 0 < p.len c := by simpa [long,hl] using h
      simpa [h,hl] using path_count (p.len c) hd
    · have hd : 1 < p.len c := by simpa [long,hl] using h
      simp [h]
      omega
  · simp [h]

theorem longLoops_bound [Fintype α] (hmi : Function.Involutive m) (hfi : Function.Involutive f) :
    (univ.filter fun a => f (m a) ≠ m (f a) ∧ f a = a).card + 6 * p.longLoops ≤
      (univ.filter fun a => f (m a) ≠ m (f a) ∧ f a ≠ a).card := by
  rw [longLoops, card_filter, card_filter, card_filter, mul_sum]
  change (∑ a, fixedMark m f a) + _ ≤ ∑ a, movedMark m f a
  rw [p.sum_slots (fixedMark m f), p.sum_slots (movedMark m f), ← sum_add_distrib]
  exact sum_le_sum fun c _ => p.component_count hmi hfi c

end GraphClustering.Cycle.Diag.Pieces
end
