module

public import CycleDiagEncodePair

/-! Count the positive block lengths, recording a matched length only
once. Trace divisions will use the same vector bound with the number
of blocks as the total. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset
namespace GraphClustering.Cycle.Diag.Encoding

variable {τ : Type*} [Fintype τ] [DecidableEq τ] {M p r N : ℕ}

def vectors (τ : Type*) [Fintype τ] [DecidableEq τ] (N : ℕ) : Finset (τ → ℕ) :=
  (Fintype.piFinset (fun _ : τ => Icc 1 N)).filter fun d => (∑ i, d i) ≤ N

theorem mem_vectors {d : τ → ℕ} :
    d ∈ vectors τ N ↔ (∀ i, 0 < d i) ∧ (∑ i, d i) ≤ N := by
  simp only [vectors, mem_filter, Fintype.mem_piFinset, mem_Icc]
  refine ⟨fun h => ⟨fun i => (h.1 i).1,h.2⟩, fun h => ⟨fun i => ⟨h.1 i,?_⟩,h.2⟩⟩
  exact (single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans h.2

theorem vectors_card (τ : Type*) [Fintype τ] [DecidableEq τ] (N : ℕ) :
    (vectors τ N).card ≤ N.choose (Fintype.card τ) := by
  let e := (Fintype.equivFin τ).symm
  let f (d : τ → ℕ) := d ∘ e
  have hf : Function.Injective f := by
    intro d d' he
    funext i
    obtain ⟨j,rfl⟩ := e.surjective i
    exact congrFun he j
  rw [← card_image_of_injective _ hf]
  refine positive_lengths_card_le _ ?_ ?_
  · intro d hd i
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
    exact (mem_vectors.mp hx).1 (e i)
  · intro d hd
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
    exact (Equiv.sum_comp e x).le.trans (mem_vectors.mp hx).2

theorem vectors_le_two (τ : Type*) [Fintype τ] [DecidableEq τ] (N : ℕ) :
    (vectors τ N).card ≤ 2 ^ N := by
  refine (vectors_card τ N).trans ?_
  have h : (range N).powersetCard (Fintype.card τ) ⊆ (range N).powerset :=
    fun _ hs => mem_powerset.mpr (mem_powersetCard.mp hs).1
  simpa only [card_powersetCard, card_powerset, card_range] using card_le_card h

open scoped Classical in
def lengths (h : τ → τ) (N : ℕ) : Finset (τ → ℕ) :=
  (vectors τ N).filter fun d => ∀ a, d (h a) = d a

theorem mem_lengths {h : τ → τ} {d : τ → ℕ} :
    d ∈ lengths h N ↔ ((∀ i, 0 < d i) ∧ (∑ i, d i) ≤ N) ∧ ∀ a, d (h a) = d a := by
  simp only [lengths, mem_filter, mem_vectors]

theorem Pairing.lengths_card {h : τ → τ} (hh : Pairing h p r) (N : ℕ) :
    (lengths h N).card ≤ N.choose (p+r) := by
  let s := (lower h)ᶜ
  have hs : Fintype.card s = p+r := by
    unfold s
    rw [Fintype.card_coe, card_compl, hh.card, hh.lower_card]
    omega
  have hbound := vectors_card s N
  rw [hs] at hbound
  refine le_trans (card_le_card_of_injOn (fun d (i : s) => d i.val) ?_ ?_) hbound
  · intro d hd
    obtain ⟨⟨hd',hsum⟩,_⟩ := mem_lengths.mp hd
    refine mem_vectors.mpr ⟨fun i => hd' i, ?_⟩
    rw [← sum_subtype s (p := fun i => i ∈ s) (fun _ => Iff.rfl) d]
    exact (sum_le_sum_of_subset (subset_univ _)).trans hsum
  · intro d hd d' hd' he
    funext i
    by_cases hi : i ∈ lower h
    · rw [← (mem_lengths.mp hd).2 i, ← (mem_lengths.mp hd').2 i]
      exact congrFun he ⟨h i,mem_compl.mpr (hh.lower_partner hi)⟩
    · exact congrFun he ⟨i,mem_compl.mpr hi⟩

end GraphClustering.Cycle.Diag.Encoding
end
