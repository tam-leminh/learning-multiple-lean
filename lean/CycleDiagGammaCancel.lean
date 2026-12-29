module

public import CycleDiagGammaPatch

/-! Cancellation of the disconnected pairings in the four-trace variance.
Adding a binary group label to the colour forces all pairs to stay in
their own group. Their cardinality is the product of the two two-trace
counts, with no sign assumptions on any of the matrix entries. -/

@[expose] public section
noncomputable section
namespace GraphClustering.Cycle.Diag.Marked
open Finset Gamma
open scoped Classical

variable {M : ℕ} {k : Fin 4 → Order M} {β : Type*} [Fintype β] [DecidableEq β]

def freq (D : Finset (Pts k)) (w : Pts k → β) (i : Fin 4) (b : β) :=
  (D.filter fun a => a.1 = i ∧ w a = b).card

def table (a b : Pair β) : Fin 4 → β → ℕ :=
  ![a.1.counts, a.2.counts, b.1.counts, b.2.counts]

private theorem wick_card (D : Finset (Pts k)) (w : Pts k → β) :
    (wickPairs Sigma.fst w D).card =
      ∏ l, Multi.crossCount (fun i => freq D w i l) := by
  unfold freq
  rw [crossCount_card Sigma.fst w D]
  apply congrArg Finset.card
  ext f
  simp only [mem_wickPairs, WickPair, mem_filter, mem_univ, true_and]

private theorem wick_full (D : Finset (Pts k)) (w : Pts k → β) (a b : Pair β)
    (h : freq D w = table a b) : (wickPairs Sigma.fst w D).card = fourCount a b := by
  rw [wick_card, h, fourCount]
  refine prod_congr rfl fun l _ => ?_
  congr 1
  funext i
  fin_cases i <;> rfl

private def splitColour (w : Pts k → β) (p : Pts k) := (block p.1, w p)

omit [Fintype β] in
private theorem split_freq (D : Finset (Pts k)) (w : Pts k → β) (i : Fin 4) (c : Bool) (l : β) :
    freq D (splitColour w) i (c,l) = if block i = c then freq D w i l else 0 := by
  by_cases hc : block i = c
  · rw [ite_eq_left hc, freq, freq]
    congr 1
    exact filter_congr fun p _ => by
      simp only [splitColour, Prod.mk.injEq]
      exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,(congrArg block h.1).trans hc,h.2⟩⟩
  · rw [ite_eq_right hc, freq]
    apply card_eq_zero.mpr
    refine eq_empty_of_forall_notMem fun p hp => ?_
    obtain ⟨_,hi,he⟩ := mem_filter.mp hp
    exact hc ((congrArg block hi).symm.trans (congrArg Prod.fst he))

private theorem wick_split (D : Finset (Pts k)) (w : Pts k → β) (a b : Pair β)
    (h : freq D w = table a b) :
    (wickPairs Sigma.fst (splitColour w) D).card = pairCount a * pairCount b := by
  rw [wick_card, Fintype.prod_prod_type, Fintype.prod_bool, mul_comm]
  simp only [split_freq, h]
  congr 1
  · refine prod_congr rfl fun l _ => ?_
    have he : (fun i => if block i = false then table a b i l else 0) =
        ![a.1.counts l,a.2.counts l,0,0] := by
      funext i
      fin_cases i <;> rfl
    rw [he, crossCount_four_right_zero]
  · refine prod_congr rfl fun l _ => ?_
    have he : (fun i => if block i = true then table a b i l else 0) =
        ![0,0,b.1.counts l,b.2.counts l] := by
      funext i
      fin_cases i <;> rfl
    rw [he, crossCount_four_left_zero]

omit [DecidableEq β] [Fintype β] in
private theorem split_filter (D : Finset (Pts k)) (w : Pts k → β) :
    (wickPairs Sigma.fst w D).filter (Shared block) = wickPairs Sigma.fst (splitColour w) D := by
  ext f
  simp only [mem_filter, mem_wickPairs, WickPair, splitColour, Prod.mk.injEq, Shared]
  constructor
  · rintro ⟨⟨hi,hd,ht,hw⟩,hb⟩
    exact ⟨hi,hd,ht,fun p => ⟨hb p,hw p⟩⟩
  · rintro ⟨hi,hd,ht,hw⟩
    exact ⟨⟨hi,hd,ht,fun p => (hw p).2⟩,fun p => (hw p).1⟩

theorem linkedCount_eq (w : Pts k → β) (x : Pick k) (a b : Pair β)
    (h : freq (rest x) w = table a b) :
    linkedCount a b = (shortened w x).card := by
  have hc := card_filter_add_card_filter_not (s := wickPairs Sigma.fst w (rest x)) (Shared block)
  rw [split_filter, wick_split _ _ a b h, wick_full _ _ a b h] at hc
  rw [linkedCount, ← hc, Nat.add_sub_cancel_left]
  rfl

end GraphClustering.Cycle.Diag.Marked
end
