module

public import PathColorTable

/-! Arithmetic work of a single coloring with shared table entries.
A membership test and a palette update are unit-cost bit-mask operations.
A table read accesses an already computed entry in the previous layer.
The colors, weights, and reciprocal colorful probability are inputs. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section

namespace GraphClustering.Path.Color

open Finset

variable {n j k : ℕ}

/-- A scalar result together with the work to compute it. -/
structure Cell where
  value : ℝ
  ops : ℕ

/-- Two table reads and one multiplication for each possible next vertex. -/
def transition (W : Mat n) (prev : Table n j) (S : Palette j) (v w u : Fin n) : Cell :=
  ⟨W v u * prev S u w, 3⟩

/-- Sum a row of contributions, charging one addition per term. -/
def accumulate (row : Fin n → Cell) : Cell :=
  ⟨∑ u, (row u).value, ∑ u, ((row u).ops + 1)⟩

/-- Per-entry overhead accounts for a color lookup, membership test,
a palette update or endpoint comparison, and a write. -/
def cell (W : Mat n) (c : Coloring n j) (k : ℕ) (prev : Table n j)
    (S : Palette j) (v w : Fin n) : Cell :=
  if c v ∈ S then ⟨0, 3⟩ else
  match k with
  | 0 => ⟨if v = w then 1 else 0, 4⟩
  | _+1 =>
    let a := accumulate (transition W prev (insert (c v) S) v w)
    ⟨a.value, a.ops + 4⟩

/-- Tabulate all entries of a layer once before starting the next layer. -/
def layer (W : Mat n) (c : Coloring n j) : ℕ → Palette j → Fin n → Fin n → Cell
  | 0 => cell W c 0 (fun _ _ _ => 0)
  | k+1 =>
      let prev := layer W c k
      cell W c (k+1) (fun S v w => (prev S v w).value)

theorem layer_value (W : Mat n) (c : Coloring n j) (k : ℕ) (S : Palette j)
    (v w : Fin n) : (layer W c k S v w).value = table W c k S v w := by
  induction k generalizing S v w with
  | zero =>
    by_cases hm : c v ∈ S <;> simp [layer, cell, hm, table]
  | succ k ih =>
    by_cases hm : c v ∈ S <;> simp [layer, cell, hm, table, accumulate, transition, ih]

theorem layer_estimate (W : Mat n) (c : Coloring n j) (v w : Fin n) :
    (layer W c j ∅ v w).value / rho j = estimate W c v w := by
  rw [layer_value, table_estimate]

theorem layer_ops (W : Mat n) (c : Coloring n j) (k : ℕ) (S : Palette j)
    (v w : Fin n) : (layer W c k S v w).ops ≤ 8 * n := by
  have hn := v.isLt
  cases k <;> by_cases hm : c v ∈ S <;>
    simp [layer, cell, hm, accumulate, transition] <;> omega

/-- Count all layers, all palettes, all ordered endpoint pairs and one
normalizing division per matrix entry. -/
def work (W : Mat n) (c : Coloring n j) : ℕ :=
  (∑ k ∈ range (j+1), ∑ S : Palette j, ∑ v, ∑ w, (layer W c k S v w).ops) + n^2

theorem work_bound (W : Mat n) (c : Coloring n j) :
    work W c ≤ 9 * n^3 * (j+1) * 2^(j+1) := by
  have hbase : n^2 ≤ n^3 * (j+1) * 2^(j+1) := by
    by_cases hn : n = 0
    · simp [hn]
    refine (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hn) (by decide : 2 ≤ 3)).trans ?_
    exact (Nat.le_mul_of_pos_right _ (Nat.succ_pos j)).trans
      (Nat.le_mul_of_pos_right _ (by positivity))
  calc
    _ ≤ (∑ _k ∈ range (j+1), ∑ _S : Palette j, ∑ _v : Fin n, ∑ _w : Fin n, 8*n) +
        n^3 * (j+1) * 2^(j+1) := by
      refine Nat.add_le_add ?_ hbase
      exact sum_le_sum fun k _ => sum_le_sum fun S _ =>
        sum_le_sum fun v _ => sum_le_sum fun w _ => layer_ops W c k S v w
    _ = _ := by
      simp only [sum_const, card_univ, card_range, Palette, Fintype.card_finset,
        Fintype.card_fin, smul_eq_mul]
      ring

end GraphClustering.Path.Color
end
