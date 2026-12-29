module

public import PathSign
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp

/-! Appendix N, Lean Lemma 18, Step 3. There is one representative of each
undirected edge. The vertex type is the support of the pattern. -/

@[expose] public section
noncomputable section

open Finset

namespace GraphClustering.Path.Pattern

variable {V : Type*} [Fintype V] [DecidableEq V]
    {E U : Finset (V × V)} {M : Finset V}

def rank (E : Finset (V × V)) : ℕ := E.card + 1 - Fintype.card V

omit [Fintype V] in
def degree (E : Finset (V × V)) (x : V) : ℕ :=
  ∑ e ∈ E, ((if e.1 = x then 1 else 0) + (if e.2 = x then 1 else 0))

def exceptional (E : Finset (V × V)) (M : Finset V) : Finset V :=
  univ.filter fun v => v ∈ M ∨ degree E v ≠ 2

omit [Fintype V] in
def touched (E : Finset (V × V)) (M : Finset V) : Finset (V × V) :=
  E.filter fun e => e.1 ∈ M ∨ e.2 ∈ M

theorem rank_eq (h : CutConnected univ E) :
    rank E + Fintype.card V = E.card + 1 := by
  let inside (s : Finset V) := E.filter fun e => e.1 ∈ s ∧ e.2 ∈ s
  let A := univ.filter fun s : Finset V => s.Nonempty ∧ s.card ≤ (inside s).card + 1
  obtain ⟨x,_⟩ := h.nonempty
  have ha : A.Nonempty := ⟨{x}, by simp [A]⟩
  obtain ⟨s, hs, hm⟩ := exists_max_image A Finset.card ha
  obtain ⟨_, hs, hb⟩ := mem_filter.mp hs
  have heq : s = univ := by
    by_contra hne
    obtain ⟨e, he, hc⟩ := h.cross s (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _, hne⟩) hs
    obtain ⟨v, hv, hu, hw⟩ : ∃ v ∉ s, e.1 ∈ insert v s ∧ e.2 ∈ insert v s := by
      rcases hc with hc | hc
      · exact ⟨e.2, hc.2, mem_insert_of_mem hc.1, mem_insert_self ..⟩
      · exact ⟨e.1, hc.2, mem_insert_self .., mem_insert_of_mem hc.1⟩
    have hi : inside s ⊂ inside (insert v s) := by
      refine ⟨?_, ?_⟩
      · intro f hf
        obtain ⟨h1, h2, h3⟩ := mem_filter.mp hf
        exact mem_filter.mpr ⟨h1, mem_insert_of_mem h2, mem_insert_of_mem h3⟩
      intro hle
      obtain ⟨_, h₁, h₂⟩ := mem_filter.mp (hle (mem_filter.mpr ⟨he,hu,hw⟩))
      exact hc.elim (fun w => w.2 h₂) (fun w => w.2 h₁)
    have ht := card_lt_card hi
    have hm' : insert v s ∈ A := by
      refine mem_filter.mpr ⟨mem_univ _, insert_nonempty .., ?_⟩
      rw [card_insert_of_notMem hv]
      omega
    have hh := hm _ hm'
    rw [card_insert_of_notMem hv] at hh
    omega
  have hh : (inside s).card ≤ E.card := card_le_card (filter_subset ..)
  rw [heq] at hb hh
  rw [card_univ] at hb
  exact Nat.sub_add_cancel (by omega : Fintype.card V ≤ E.card + 1)

theorem degree_sum (E : Finset (V × V)) : (∑ v, degree E v) = 2 * E.card := by
  unfold degree
  rw [sum_comm]
  simp [sum_add_distrib, mul_comm]

theorem prod_degrees (E : Finset (V × V)) (Y : V → ℝ) :
    (∏ e ∈ E, Y e.1 * Y e.2) = ∏ v, Y v ^ degree E v := by
  simp only [degree, ← prod_pow_eq_pow_sum]
  rw [prod_comm]
  refine prod_congr rfl fun e _ => ?_
  simp only [pow_add, prod_mul_distrib]
  simp

/-- Mark every leaf, including the vertex in a singleton pattern. The
exceptional sites include the marks and every vertex of degree other than two. -/
theorem exceptional_card (hm : ∀ v, v ∉ M → 2 ≤ degree E v) :
    (exceptional E M).card ≤ 2 * rank E + 3 * M.card := by
  have aux (v : V) :
      2 + (if v ∈ M ∨ degree E v ≠ 2 then 1 else 0) ≤
        degree E v + 3 * (if v ∈ M then 1 else 0) := by
    by_cases hv : v ∈ M
    · simp [hv]
    · have := hm v hv
      simp only [hv, false_or, ite_false]
      split <;> omega
  have h := sum_le_sum (s := univ) (fun v _ => aux v)
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_boole, sum_boole, degree_sum,
    sum_const, card_univ, smul_eq_mul] at h
  have he : (univ.filter fun v => v ∈ M) = M := by ext; simp
  rw [he, Nat.cast_id, Nat.cast_id] at h
  unfold exceptional rank
  omega

theorem degree_budget (E : Finset (V × V)) (M : Finset V) :
    (∑ v ∈ exceptional E M, degree E v) + 2 * (Fintype.card V - (exceptional E M).card)
      = 2 * E.card := by
  rw [← degree_sum]
  conv_rhs => rw [← sum_add_sum_compl (exceptional E M)]
  have h : ∀ v ∈ (exceptional E M)ᶜ, degree E v = 2 := by
    simp [exceptional]
  rw [sum_congr rfl h, sum_const, card_compl, smul_eq_mul, mul_comm]

theorem exceptional_degrees (hm : ∀ v, v ∉ M → 2 ≤ degree E v) :
    (∑ v ∈ exceptional E M, degree E v) ≤ 6 * rank E + 6 * M.card := by
  have h := degree_budget E M
  have h' := exceptional_card hm
  unfold rank at *
  omega

theorem touched_card (hm : ∀ v, v ∉ M → 2 ≤ degree E v) :
    (touched E M).card ≤ 6 * rank E + 6 * M.card := by
  refine le_trans ?_ (exceptional_degrees hm)
  unfold touched degree
  rw [sum_comm, card_filter]
  apply sum_le_sum
  intro e _
  rw [sum_add_distrib, sum_ite_eq, sum_ite_eq]
  by_cases hx : e.1 ∈ M <;> by_cases hy : e.2 ∈ M <;>
    simp [exceptional, hx, hy]

end GraphClustering.Path.Pattern
end
