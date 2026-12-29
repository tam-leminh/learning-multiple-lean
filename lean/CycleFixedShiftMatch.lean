module

public import CycleFixedShiftBase
public import CycleDegrees

/-! Selecting actual slot pairs for each feasible multiplicity vector. -/

@[expose] public section
open Finset
namespace GraphClustering.Cycle
noncomputable section

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
variable {k l : ℕ}

theorem slotDegree_sum (w : Slot k → β) :
    ∑ b, slotDegree w b = 2*k := by
  have h := Fintype.sum_fiberwise' w (fun _ => (1 : ℕ))
  simpa [slotDegree_apply, Slot, Nat.mul_comm] using h

theorem slotDegree_product (w : Slot k → β) (m : β → ℝ) :
    ∏ b, m b ^ slotDegree w b = ∏ i, m (w i) := by
  simpa only [slotDegree_apply, prod_const, card_univ] using Fintype.prod_fiberwise' w m

omit [Fintype β] in
private theorem select_fibres (w : α → β) (q : β → ℕ) (h : ∀ b, q b ≤ slotDegree w b) :
    ∃ e : (Σ b, Fin (q b)) → α, Function.Injective e ∧ ∀ t, w (e t) = t.1 := by
  have h' (b : β) : Nonempty (Fin (q b) ↪ {a // w a = b}) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fin, ← slotDegree_apply]
    exact h b
  let e (b : β) := Classical.choice (h' b)
  refine ⟨fun t => (e t.1 t.2).1, ?_, fun t => (e t.1 t.2).2⟩
  rintro ⟨b, i⟩ ⟨c, j⟩ hij
  have hbc : b = c := (e b i).2.symm.trans ((congrArg w hij).trans (e c j).2)
  subst c
  have hi : i = j := (e b).injective (Subtype.ext hij)
  rw [hi]

/-- An injection into the second trace can be extended arbitrarily
outside the chosen subset of the first trace. -/
theorem compatible_partial_match [NeZero l] (w : Slot k → β) (v : Slot l → β)
    (q : β → ℕ) (hw : ∀ b, q b ≤ slotDegree w b) (hv : ∀ b, q b ≤ slotDegree v b)
    (hq : 0 < ∑ b, q b) (hr : (∑ b, q b) < 2*k ∨ (∑ b, q b) < 2*l) :
    ∃ (s : Finset (Slot k)) (f : Slot k → Slot l),
      s.card = ∑ b, q b ∧ partialMatch s f ∧ ∀ i ∈ s, w i = v (f i) := by
  obtain ⟨a, ha, he⟩ := select_fibres w q hw
  obtain ⟨b, hb, hf⟩ := select_fibres v q hv
  let s := univ.image a
  let f := Function.extend a b (fun _ => ((0 : Fin l), false))
  have hcard : s.card = ∑ x, q x := by
    rw [show s = univ.image a from rfl, card_image_of_injective _ ha, card_univ]
    simp
  have hfa (x) : f (a x) = b x := ha.extend_apply _ _ x
  refine ⟨s, f, hcard, ⟨card_pos.mp (hq.trans_eq hcard.symm), ?_, hcard.symm ▸ hr⟩, ?_⟩
  · intro i hi j hj hij
    obtain ⟨x, _, rfl⟩ := mem_image.mp hi
    obtain ⟨y, _, rfl⟩ := mem_image.mp hj
    rw [hfa, hfa] at hij
    exact congrArg a (hb hij)
  · intro i hi
    obtain ⟨x, _, rfl⟩ := mem_image.mp hi
    rw [hfa, he, hf]

end
end GraphClustering.Cycle
