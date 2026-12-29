module

public import CycleGammaMarks

/-! Regroup by four traces before choosing the two differentiated
coordinates. After normalizing by the trace lengths, the multiplicity
is bounded by the number of linked pairings of the original traces. -/

@[expose] public section
open Finset MeasureTheory ProbabilityTheory
namespace GraphClustering.Cycle.Gamma
noncomputable section

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

def marks (a b : Pair σ) : ℝ :=
  ((markedCount a b : ℝ) / ((∑ l, a.1.counts l : ℕ) * (∑ m, b.1.counts m : ℕ) : ℕ))

def weight (a : Pair σ) : ℝ :=
  a.1.scalar * (∑ l, a.1.counts l : ℕ) * a.2.scalar

theorem marks_nonneg (a b : Pair σ) : 0 ≤ marks a b := by
  unfold marks
  positivity

theorem marks_le (a b : Pair σ) : marks a b ≤ linkedCount a b := by
  unfold marks
  by_cases h : (∑ l, a.1.counts l) * (∑ m, b.1.counts m) = 0
  · rw [h, Nat.cast_zero, div_zero]
    positivity
  · rw [div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero h), mul_comm]
    exact_mod_cast markedCount_le a b

/-- For a nonzero coefficient, the traces within each of the two pairs
share an entry, and there is also an entry joining the two pairs.
Thus the four labelled traces are connected at the level of entries. -/
theorem marks_support {a b : Pair σ} (h : marks a b ≠ 0) :
    (∃ l, 0 < a.1.counts l ∧ 0 < a.2.counts l) ∧
    (∃ m, 0 < b.1.counts m ∧ 0 < b.2.counts m) ∧
    (∃ t, 0 < a.1.counts t + a.2.counts t ∧ 0 < b.1.counts t + b.2.counts t) := by
  have hc : 0 < linkedCount a b := by
    have hp := lt_of_lt_of_le (lt_of_le_of_ne (marks_nonneg a b) (Ne.symm h)) (marks_le a b)
    exact_mod_cast hp
  have hm : markedCount a b ≠ 0 := by
    intro he
    exact h (by simp [marks, he])
  unfold markedCount at hm
  obtain ⟨l, _, hl⟩ := exists_ne_zero_of_sum_ne_zero hm
  obtain ⟨m, _, hu⟩ := exists_ne_zero_of_sum_ne_zero hl
  have hp := Nat.pos_of_ne_zero (left_ne_zero_of_mul hu)
  have split_nat (x y : ℕ) (hp : 0 < x*y) : 0 < x ∧ 0 < y :=
    ⟨Nat.pos_of_ne_zero (left_ne_zero_of_mul hp.ne'),
      Nat.pos_of_ne_zero (right_ne_zero_of_mul hp.ne')⟩
  obtain ⟨ha, hb⟩ := split_nat _ _ hp
  exact ⟨⟨l, split_nat _ _ ha⟩, ⟨m, split_nat _ _ hb⟩, linkedCount_shared hc⟩

theorem sum_linked_mark (a b : Pair σ)
    (ha : (∑ l, a.1.counts l) ≠ 0) (hb : (∑ m, b.1.counts m) ≠ 0) :
    (∑ l, ∑ m, linked (markPair a l) (markPair b m)) = weight a * weight b * marks a b := by
  have he : (∑ l, ∑ m, linked (markPair a l) (markPair b m)) =
      a.1.scalar * a.2.scalar * (b.1.scalar * b.2.scalar) * markedCount a b := by
    rw [markedCount, Nat.cast_sum, mul_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [Nat.cast_sum, mul_sum]
    refine sum_congr rfl fun m _ => ?_
    rw [linked_eq]
    simp only [markPair, Term.mark, Nat.cast_mul]
    ring
  rw [he, weight, weight, marks, Nat.cast_mul]
  have ha' : ((∑ l, a.1.counts l : ℕ) : ℝ) ≠ 0 := by exact_mod_cast ha
  have hb' : ((∑ l, b.1.counts l : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hb
  field_simp

variable {ι κ I R : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    [Fintype R] [DecidableEq R] (M : ℕ)

theorem traceTerm_length (a : ℕ → ℝ) (H : Matrix ι ι ℝ) (r : R)
    (t : TraceChoice (ι × κ) M) :
    ∑ l, (traceTerm M a H r t).counts l = 2 * t.1.val := by
  rw [Fintype.sum_prod_type, sum_eq_single r]
  · simpa [traceTerm, Multi.degree, Fintype.card_subtype, Slot, Nat.mul_comm] using
      Fintype.sum_fiberwise' t.2 (fun _ => (1 : ℕ))
  · intro q _ hq
    simp [traceTerm, Ne.symm hq]
  · simp

abbrev TracePair (β : Type*) (M : ℕ) := TraceChoice β M × TraceChoice β M

variable (A : I → Coordinate ι κ) (s : I → R) (i j : I)

def beforeMark (u : TracePair (ι × κ) M) : Pair (R × ι × κ) :=
  (traceTerm M (fun k => (A i).c k / (2*k)) (A i).H (s i) u.1,
    traceTerm M (A j).c (A j).H (s j) u.2)

theorem beforeMark_pos (u : TracePair (ι × κ) M) :
    (∑ l, (beforeMark M A s i j u).1.counts l) ≠ 0 := by
  simp only [beforeMark, traceTerm_length]
  have h := (mem_Icc.mp u.1.1.property).1
  omega

theorem weight_beforeMark (u : TracePair (ι × κ) M) :
    weight (beforeMark M A s i j u) =
      (traceTerm M (A i).c (A i).H (s i) u.1).scalar *
      (traceTerm M (A j).c (A j).H (s j) u.2).scalar := by
  simp only [weight, beforeMark, traceTerm_length]
  have h : 0 < u.1.1.val := lt_of_lt_of_le (by decide : 0 < 3) (mem_Icc.mp u.1.1.property).1
  simp only [traceTerm, Nat.cast_mul, Nat.cast_ofNat]
  field_simp

omit [DecidableEq σ] in
private theorem sum_swap_blocks {T L : Type*} [Fintype T] [Fintype L] (p : L × T → Pair σ) :
    (∑ u, ∑ v, linked (p u) (p v)) =
      ∑ t, ∑ w, ∑ l, ∑ m, linked (p (l,t)) (p (m,w)) := by
  rw [Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_comm]
  rw [Fintype.sum_prod_type]
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  rw [sum_comm]

/-- The four-trace sum in (66) with all distinguished pairs already
summed out. The coefficients are those of the scores themselves. -/
theorem fourTraceSum_regroup :
    fourTraceSum M A s i j =
      ∑ u, ∑ v, weight (beforeMark M A s i j u) * weight (beforeMark M A s i j v) *
        marks (beforeMark M A s i j u) (beforeMark M A s i j v) := by
  rw [fourTraceSum, sum_swap_blocks (L := R × ι × κ) (T := TracePair (ι × κ) M)
    (markedPair M A s i j)]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  exact sum_linked_mark (beforeMark M A s i j u) (beforeMark M A s i j v)
    (beforeMark_pos M A s i j u) (beforeMark_pos M A s i j v)

end
end GraphClustering.Cycle.Gamma
