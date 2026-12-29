module

public import PathColor
public import Mathlib.Data.Fintype.Powerset

/-! The subset recurrence for the colorful path sum. The table is filled
backwards, keeping the endpoint fixed and excluding colors used before
the current vertex. Layer k uses only layer k−1. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section

namespace GraphClustering.Path.Color

open Finset

variable {n j k : ℕ}

abbrev Palette (j : ℕ) := Finset (Fin (j+1))
abbrev Table (n j : ℕ) := Palette j → Fin n → Fin n → ℝ

def table (W : Mat n) (c : Coloring n j) : ℕ → Table n j
  | 0, S, v, w => if c v ∈ S then 0 else if v = w then 1 else 0
  | k+1, S, v, w => if c v ∈ S then 0 else
      ∑ u, W v u * table W c k (insert (c v) S) u w

private def valid (c : Coloring n j) (S : Palette j) (p : Fin (k+1) → Fin n) : Prop :=
  Function.Injective (c ∘ p) ∧ ∀ i, c (p i) ∉ S

private lemma valid_cons (c : Coloring n j) (S : Palette j)
    (v : Fin n) (p : Fin (k+1) → Fin n) :
    valid c S (Fin.cons v p) ↔ c v ∉ S ∧ valid c (insert (c v) S) p := by
  have h : c ∘ Fin.cons v p = Fin.cons (c v) (c ∘ p) := by
    ext i
    cases i using Fin.cases <;> simp
  unfold valid
  rw [h, Fin.cons_injective_iff, Fin.forall_fin_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, mem_insert, Set.mem_range,
    Function.comp_apply, not_exists, not_or, forall_and]
  tauto

private lemma product_cons (W : Mat n) (v : Fin n) (p : Fin (k+1) → Fin n) :
    product W (Fin.cons v p) = W v (p 0) * product W p := by
  unfold product
  rw [Fin.prod_univ_succ]
  simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, ← Fin.succ_castSucc]

open scoped Classical in
private def trails (W : Mat n) (c : Coloring n j) (k : ℕ) (S : Palette j)
    (v w : Fin n) : ℝ :=
  ∑ p : Fin (k+1) → Fin n,
    if valid c S p ∧ p 0 = v ∧ p (Fin.last k) = w then product W p else 0

private lemma trails_zero (W : Mat n) (c : Coloring n j) (S : Palette j) (v w : Fin n) :
    trails W c 0 S v w = if c v ∈ S then 0 else if v = w then 1 else 0 := by
  classical
  unfold trails
  rw [sum_eq_single (fun _ => v)]
  · have hi : Function.Injective (c ∘ fun _ : Fin 1 => v) :=
      fun _ _ _ => Subsingleton.elim _ _
    by_cases hm : c v ∈ S <;> simp [valid, hi, hm, product]
  · intro p _ hp
    apply ite_eq_right
    intro h
    exact hp (funext fun i => (congrArg p (show i = 0 by omega)).trans h.2.1)
  · simp

private lemma trails_step (W : Mat n) (c : Coloring n j) (k : ℕ) (S : Palette j)
    (v w : Fin n) :
    trails W c (k+1) S v w = if c v ∈ S then 0 else
      ∑ u, W v u * trails W c k (insert (c v) S) u w := by
  classical
  let e := Fin.consEquiv (n := k+1) (fun _ => Fin n)
  unfold trails
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, sum_eq_single v]
  · change (∑ p : Fin (k+1) → Fin n, if valid c S (Fin.cons v p) ∧
        Fin.cons (α := fun _ => Fin n) v p 0 = v ∧
        Fin.cons (α := fun _ => Fin n) v p (Fin.last (k+1)) = w
        then product W (Fin.cons v p) else 0) = _
    simp only [valid_cons, Fin.cons_zero, show Fin.last (k+1) = (Fin.last k).succ by rfl,
      Fin.cons_succ,
      product_cons, true_and]
    by_cases hm : c v ∈ S
    · simp [hm]
    simp only [hm, not_false_eq_true, true_and, ↓reduceIte, mul_sum]
    rw [sum_comm (s := (univ : Finset (Fin n)))]
    apply sum_congr rfl
    intro p _
    rw [sum_eq_single (p 0)]
    · simp only [true_and, mul_ite, mul_zero]
    · intro u _ hu
      rw [ite_eq_right (fun h => hu h.2.1.symm), mul_zero]
    · simp
  · intro x _ hx
    apply sum_eq_zero
    intro p _
    apply ite_eq_right
    intro h
    exact hx h.2.1
  · simp

private theorem table_trails (W : Mat n) (c : Coloring n j) (k : ℕ) :
    table W c k = trails W c k := by
  induction k with
  | zero => funext S v w; rw [table, trails_zero]
  | succ k ih => funext S v w; rw [table, ih, trails_step]

/-- The empty initial exclusion set gives exactly the color-coding estimator. -/
theorem table_estimate (W : Mat n) (c : Coloring n j) (v w : Fin n) :
    table W c j ∅ v w / rho j = estimate W c v w := by
  rw [table_trails, estimate]
  simp only [trails, colorful, valid, notMem_empty, not_false_eq_true, implies_true, and_true]

end GraphClustering.Path.Color
end
