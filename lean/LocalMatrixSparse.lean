module

public import LocalMatrixDegree

/-! A common bound on every entry and on the number of nonzero
entries in every row, independent of the graph size. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section

open Finset GraphClustering.Degree
open scoped Classical

namespace GraphClustering.LocalLaw

variable {n : ℕ}

private lemma hit_nonneg (a : Atom) (f : Place a n) (g : Graph n) : 0 ≤ hit a f g := by
  unfold hit
  split <;> norm_num

private lemma entry_nonneg (a : Atom) (g : Graph n) (v u : Fin n) :
    0 ≤ atomEntry a g v u := by
  apply sum_nonneg
  intro f _
  split
  · exact hit_nonneg _ _ _
  · exact le_rfl

private lemma entry_one (a : Atom) (g : Graph n) (v u : Fin n)
    (h : atomEntry a g v u ≠ 0) : 1 ≤ atomEntry a g v u := by
  unfold atomEntry at *
  obtain ⟨f,hf,he⟩ := exists_ne_zero_of_sum_ne_zero h
  apply le_trans _ (single_le_sum (f := fun p : Place a n =>
      if p 0 = v ∧ p (Fin.last a.1) = u then hit a p g else 0)
      (fun p _ => by split; exact hit_nonneg _ _ _; exact le_rfl) hf)
  unfold hit at *
  split_ifs at * <;> simp_all

private lemma oriented_sum (a : Atom) (g : Graph n) (v : Fin n) (rev : Bool) :
    (∑ u, if rev then atomEntry a g u v else atomEntry a g v u) ≤
      ((atomDegree a:ℝ)^a.1) := by
  have hc : (Fintype.card {f // active a g rev v f} : ℝ) ≤ (atomDegree a:ℝ)^a.1 := by
    exact_mod_cast active_count a g rev v
  apply le_trans _ hc
  apply le_of_eq
  rw [Fintype.card_subtype, ← sum_boole]
  cases rev <;> simp only [Bool.false_eq_true, ↓reduceIte, atomEntry] <;>
    rw [sum_comm] <;> apply sum_congr rfl <;> intro f _
  · rw [sum_eq_single (f (Fin.last a.1))]
    · by_cases h : occurs (line a.1) a.2 f g <;> simp [active, orient, hit, h]
    · intro u _ hu
      simp [Ne.symm hu]
    · simp
  · rw [sum_eq_single (f 0)]
    · by_cases h : occurs (line a.1) a.2 f g <;> simp [active, orient, hit, h]
    · intro u _ hu
      simp [Ne.symm hu]
    · simp

private def rowMass (s : Finset Atom) (w : Atom → ℝ) (g : Graph n) (v u : Fin n) : ℝ :=
  ∑ a ∈ s, (|w a|+1) * atomEntry a g v u

private lemma directed_bound (s : Finset Atom) (w : Atom → ℝ) (g : Graph n) (v u : Fin n) :
    |directed s w g v u| ≤ rowMass s w g v u := by
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun a _ => ?_
  rw [abs_mul, abs_of_nonneg (entry_nonneg a g v u)]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (entry_nonneg _ _ _ _)

private lemma directed_one (s : Finset Atom) (w : Atom → ℝ) (g : Graph n) (v u : Fin n)
    (h : directed s w g v u ≠ 0) : 1 ≤ rowMass s w g v u := by
  simp only [directed, Matrix.of_apply] at h
  obtain ⟨a,ha,he⟩ := exists_ne_zero_of_sum_ne_zero h
  have hp := entry_one a g v u (right_ne_zero_of_mul he)
  apply le_trans _ (single_le_sum (f := fun b => (|w b|+1) * atomEntry b g v u)
    (fun b _ => mul_nonneg (by positivity) (entry_nonneg _ _ _ _)) ha)
  exact one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (abs_nonneg _)) hp

private def radius (s : Finset Atom) (w : Atom → ℝ) : ℝ :=
  ∑ a ∈ s, (|w a|+1) * (atomDegree a:ℝ)^a.1

private lemma mass_row (s : Finset Atom) (w : Atom → ℝ) (g : Graph n)
    (v : Fin n) (rev : Bool) :
    (∑ u, if rev then rowMass s w g u v else rowMass s w g v u) ≤ radius s w := by
  cases rev with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, rowMass]
    rw [sum_comm]
    refine sum_le_sum fun a _ => ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (oriented_sum a g v false) (by positivity)
  | true =>
    simp only [↓reduceIte, rowMass]
    rw [sum_comm]
    refine sum_le_sum fun a _ => ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (oriented_sum a g v true) (by positivity)

/-- Neither the graph size nor the realized degree histogram enters D.
The bound also holds for all upper-triangular observations in the graph law. -/
theorem localMatrix_sparse (s : Finset Atom) (w : Atom → ℝ) :
    ∃ D : ℕ, 0 < D ∧ ∀ {n : ℕ} (g : Graph n), Path.Upper g →
      (∀ i k, |localMatrix s w g i k| ≤ (D:ℝ)) ∧
      (∀ i, (univ.filter (fun k => localMatrix s w g i k ≠ 0)).card ≤ D) := by
  let D := ⌈radius s w + radius s w⌉₊ + 1
  have hD : radius s w + radius s w ≤ (D:ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
  refine ⟨D,Nat.succ_pos _,?_⟩
  intro n g _
  let F := fun v u => rowMass s w g v u + rowMass s w g u v
  have hp (v u : Fin n) : 0 ≤ rowMass s w g v u :=
    (abs_nonneg _).trans (directed_bound s w g v u)
  have hs (i : Fin n) : ∑ k, F i k ≤ (D:ℝ) := by
    unfold F
    rw [sum_add_distrib]
    exact (add_le_add (mass_row s w g i false) (mass_row s w g i true)).trans hD
  constructor
  · intro i k
    apply le_trans _ (hs i)
    apply le_trans _ (single_le_sum (f := F i) (fun u _ => add_nonneg (hp i u) (hp u i))
      (mem_univ k))
    rw [localMatrix, Matrix.of_apply, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    apply le_trans (div_le_self (abs_nonneg _) (by norm_num : (1:ℝ) ≤ 2))
    exact (abs_add_le _ _).trans (add_le_add (directed_bound s w g i k)
      (directed_bound s w g k i))
  · intro i
    apply Nat.cast_le (α := ℝ) |>.mp
    rw [← sum_boole]
    apply le_trans _ (hs i)
    refine sum_le_sum fun k _ => ?_
    split
    next h =>
      by_cases h1 : directed s w g i k = 0
      · have h2 : directed s w g k i ≠ 0 := by
          intro he
          exact h (by simp [localMatrix, h1, he])
        exact (directed_one s w g k i h2).trans (le_add_of_nonneg_left (hp i k))
      · exact (directed_one s w g i k h1).trans (le_add_of_nonneg_right (hp k i))
    next => exact add_nonneg (hp i k) (hp k i)

end GraphClustering.LocalLaw
end
