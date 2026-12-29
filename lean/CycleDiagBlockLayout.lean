module

public import CycleDiagBlockRun
public import CycleDiagBlockLength

/-! After a rotation to a break on every residual trace, take the lengths
between successive cuts. Each labelled position occurs exactly once. -/

@[expose] public section
noncomputable section
open Finset
namespace GraphClustering.Cycle.Diag.Cut

variable {τ : Type*} {M : ℕ} {k : τ → Order M} {f : Pts k → Pts k}

structure Layout (k : τ → Order M) (f : Pts k → Pts k) where
  d : τ → ℕ
  start : Origins k
  len : Blocks d → ℕ
  total : ∀ i, (∑ j, len ⟨i,j⟩) = 2 * (k i).val
  run : ∀ b, Run f false (blockPos (@advance) start len b) (len b)
  cover : ∀ x : Pts k, ∃ b i, i < len b ∧ blockPos (@advance) start len b i = x

theorem layout_exists (hr : Residual k f) : Nonempty (Layout k f) := by
  choose x hx using origin hr
  let T (i : τ) (t : ℕ) : Pts k := ⟨i,advance (x i) t⟩
  have hout (i : τ) (t : ℕ) : broken f false (T i t) ↔ broken f true (T i (t+1)) := by
    rw [show T i (t+1) = turn false (T i t) from (advance_step x i t).symm]
    exact (broken_turn f false _).symm
  have h0 (i : τ) : broken f true (T i 0) := hx i
  have hN (i : τ) : broken f true (T i (2*(k i).val)) := by
    unfold T
    rw [advance_cycle]
    exact hx i
  choose d l h using fun i => exists_lengths (fun j => broken f true (T i j)) (h0 i) (hN i)
  refine ⟨⟨d, x, fun b => l b.1 b.2, fun i => (h i).1, ?_, ?_⟩⟩
  · rintro ⟨i,j⟩
    let s := ∑ m ∈ Iio j, l i m
    change Run f false (fun r => T i (s+r)) (l i j)
    obtain ⟨hp,hl,hr',hn⟩ := (h i).2.1 j
    refine ⟨hp,hl,?_,?_⟩
    · rw [hout, show s + (l i j-1) + 1 = s+l i j by omega]
      exact hr'
    intro r hr
    rw [hout, ← Nat.add_assoc]
    exact ⟨hn (r+1) (by omega) hr, advance_step x i (s+r)⟩
  · rintro ⟨i,y⟩
    obtain ⟨m,hm,he⟩ := advance_cover (x i) y
    obtain ⟨j,t,ht,hj⟩ := (h i).2.2 m hm
    refine ⟨⟨i,j⟩,t,ht,?_⟩
    change T i ((∑ r ∈ Iio j, l i r)+t) = _
    rw [hj]
    unfold T
    rw [he]

namespace Layout

variable (D : Layout k f)

abbrev point (b : Blocks D.d) := blockPos (@advance) D.start D.len b

theorem positive (b : Blocks D.d) : 0 < D.len b := (D.run b).pos

abbrev Cell := Σ b, Fin (D.len b)

def read (z : D.Cell) := D.point z.1 z.2.val

variable [Fintype τ]

theorem card_cells : Fintype.card D.Cell = Fintype.card (Pts k) := by
  simp only [Cell, Blocks, Fintype.card_sigma, Fintype.card_fin, Fintype.sum_sigma,
    D.total, Pts, Slot, Fintype.card_prod, Fintype.card_bool, mul_comm]

theorem read_bijective : Function.Bijective D.read := by
  refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨?_,D.card_cells⟩
  intro a
  obtain ⟨b,i,hi,h⟩ := D.cover a
  exact ⟨⟨b,i,hi⟩,h⟩

/-- Equal positions identify the block, even when the two bit labels
belong to the same index pair. -/
theorem point_inj {b c : Blocks D.d} {i j : ℕ} (hi : i < D.len b) (hj : j < D.len c)
    (he : D.point b i = D.point c j) : b = c := by
  have hh : (⟨b,i,hi⟩ : D.Cell) = ⟨c,j,hj⟩ := D.read_bijective.1 he
  exact congrArg Sigma.fst hh

end Layout
end GraphClustering.Cycle.Diag.Cut
end
