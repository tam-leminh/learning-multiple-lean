module

public import CycleDiagBlockEnds

/-! Appendix P, Lean Lemma 22, Steps 2 and 3. Every trace has a noise block.
The predecessor of a mean block is a noise block, with distinct predecessors
for distinct mean blocks. Cut and match each labelled trace, recording
one rotation and the oriented ordered blocks. -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace GraphClustering.Cycle.Diag

variable {τ : Type*} {M : ℕ} {k : τ → Order M} {f : Pts k → Pts k} {mix : Bool}

namespace Cut.Layout

theorem predecessor (D : Layout k f) (b : Blocks D.d) :
    ∃ c, D.point c (D.len c - 1) = turn true (D.point b 0) := by
  obtain ⟨c,i,hi,he⟩ := D.cover (turn true (D.point b 0))
  have hc : i = D.len c - 1 := by
    apply ((D.run c).outgoing hi).mp
    rw [he]
    exact (broken_turn f true _).mpr (D.run b).first
  subst i
  exact ⟨c,he⟩

namespace Pairing
variable {D : Layout k f} (Q : D.Pairing) [Fintype τ] [DecidableEq τ]

theorem traces_to_moved (hv : Valid k mix f) :
    Fintype.card τ ≤ (univ.filter fun b => Q.partner b ≠ b).card := by
  rw [← card_univ]
  refine card_le_card_of_surjOn Sigma.fst ?_
  intro i _
  obtain ⟨x,hx⟩ := hv.noise i
  obtain ⟨b,t,ht,he⟩ := D.cover ⟨i,x⟩
  refine ⟨b,mem_filter.mpr ⟨mem_univ _,?_⟩,congrArg Sigma.fst he⟩
  intro h
  have he' := (Q.fixed_at hv b ht).mpr h
  exact hx ((congrArg f he.symm).trans (he'.trans he))

theorem fixed_to_moved (hv : Valid k mix f) :
    (univ.filter fun b => Q.partner b = b).card ≤
      (univ.filter fun b => Q.partner b ≠ b).card := by
  choose pre hp using D.predecessor
  refine card_le_card_of_injOn pre ?_ ?_
  · intro b hb
    have hf := (Q.fixed_at hv b (D.positive b)).mpr (mem_filter.mp hb).2
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro h
    have hi : D.len (pre b)-1 < D.len (pre b) := by have := D.positive (pre b); omega
    have hf' := (Q.fixed_at hv (pre b) hi).mpr h
    rw [hp b] at hf'
    apply (D.run b).first
    change f (turn true (D.point b 0)) = mate k (color true (D.point b 0)) (f (D.point b 0))
    rw [hf',hf]
    rfl
  · intro b _ c _ he
    have hh := hp b
    rw [he,hp c] at hh
    apply D.point_inj (D.positive b) (D.positive c)
    have ht := congrArg (turn false) hh.symm
    simpa only [show false = !true by rfl, turn_inv] using ht

end Pairing
end Cut.Layout

variable [Fintype τ] [DecidableEq τ]

/-- Cut every trace at its breaks. Matched noise strings have the same
positive length and correspond either in order or in reverse order. -/
theorem block_diagram (hv : Valid k mix f) (hr : Residual k f) :
    Nonempty (BlockDiagram (@advance) k f) := by
  obtain ⟨D⟩ := Cut.layout_exists hr
  obtain ⟨Q⟩ := D.pairing_exists hv
  exact ⟨⟨D.d, D.start, D.len, Q.partner, Q.rev, D.positive, D.total,
    Q.inv hv, Q.same, Q.fixed_card hv, Q.moved_card hv, D.cover, Q.act⟩⟩

/-- Each mean run has two ends. A pair of noise strings has four.
These counts also hold for length-one strings and for traces having only
one break, where the closing factor contributes two ends. -/
theorem block_counts (hv : Valid k mix f) (hr : Residual k f) :
    Fintype.card τ ≤ 2 * P k f ∧ R k f ≤ 2 * P k f ∧
      ends k f true = 2 * R k f ∧ ends k f false = 4 * P k f := by
  obtain ⟨D⟩ := Cut.layout_exists hr
  obtain ⟨Q⟩ := D.pairing_exists hv
  have hu := Q.traces_to_moved hv
  have hv' := Q.fixed_to_moved hv
  rw [Q.moved_card hv] at hu
  rw [Q.moved_card hv, Q.fixed_card hv] at hv'
  refine ⟨hu,hv',?_,?_⟩
  · simpa [Q.fixed_card hv] using Q.ends_eq hv true
  · have hh : ends k f false = 2 * (univ.filter fun b => Q.partner b ≠ b).card :=
      by simpa using Q.ends_eq hv false
    rw [hh, Q.moved_card hv]
    omega

theorem traces_le (hv : Valid k mix f) (hr : Residual k f) : Fintype.card τ ≤ 2*P k f :=
  (block_counts hv hr).1

theorem runs_le (hv : Valid k mix f) (hr : Residual k f) : R k f ≤ 2*P k f :=
  (block_counts hv hr).2.1

theorem ends_true (hv : Valid k mix f) (hr : Residual k f) : ends k f true = 2*R k f :=
  (block_counts hv hr).2.2.1

theorem ends_false (hv : Valid k mix f) (hr : Residual k f) : ends k f false = 4*P k f :=
  (block_counts hv hr).2.2.2

end GraphClustering.Cycle.Diag
end
