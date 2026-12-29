module

public import PathMatrix

/-! Appendix N, Lean Lemma 18, Step 4. A finite basis for the truncated raw
matrix. Each basis term fixes the two endpoint degrees and the path length.
The positive reference interaction stays on the path in the basis term. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section

namespace GraphClustering.Path.Basis

open Finset Matrix

abbrev Index (D L : ℕ) := (Fin (D+1) × Fin (D+1)) × Fin (L+1)

variable {D L n : ℕ} {t₀ B : ℝ} {e : Candidate}

def truncate (D : ℕ) (e : Candidate) : Candidate where
  g k := if k ≤ D then e.g k else 0
  h k := if k ≤ D then e.h k else 0
  t := e.t

def factor (d : Data n) (t₀ : ℝ) (r : Index D L) : Mat n :=
  Matrix.of fun v w =>
    if degree d v = r.1.1.val ∧ degree d w = r.1.2.val then
      if r.2.val = 0 then (if v = w then 1 else 0)
      else t₀ ^ r.2.val * coefficient (centered d) r.2.val v w
    else 0

def scalar (e : Candidate) (t₀ : ℝ) (r : Index D L) : ℝ :=
  if r.2.val = 0 then e.g r.1.1.val
  else (e.t / t₀) ^ r.2.val * (e.h r.1.1.val * e.h r.1.2.val)

/-- Only boundedness of the degree functions and |t| ≤ t₀ is needed. -/
structure Bounded (t₀ B : ℝ) (e : Candidate) : Prop where
  g : ∀ i, |e.g i| ≤ B
  h : ∀ i, |e.h i| ≤ B
  t : |e.t| ≤ t₀

theorem scalar_bound (ht : 0 < t₀) (he : Bounded t₀ B e) (r : Index D L) :
    |scalar e t₀ r| ≤ max B (B ^ 2) := by
  unfold scalar
  split
  · exact (he.g _).trans (le_max_left _ _)
  have ht' : |e.t / t₀| ≤ 1 := by
    rw [abs_div, abs_of_pos ht, div_le_one ht]
    exact he.t
  rw [abs_mul, abs_pow, abs_mul]
  apply le_trans _ (le_max_right _ _)
  rw [sq]
  apply le_trans (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (abs_nonneg _) ht'))
  exact mul_le_mul (he.h _) (he.h _) (abs_nonneg _) ((abs_nonneg _).trans (he.h 0))

theorem raw_eq_truncate (d : Data n) (L : ℕ) (e : Candidate)
    (hd : ∀ v, degree d v ≤ D) :
    raw d L e = raw d L (truncate D e) := by
  ext v w
  simp only [raw_entry, truncate, ite_eq_left (hd _)]

private theorem outside (d : Data n) (L : ℕ) (e : Candidate) (v w : Fin n)
    (h : ¬(degree d v ≤ D ∧ degree d w ≤ D)) :
    raw d L (truncate D e) v w = 0 := by
  rw [raw_entry]
  by_cases hv : degree d v ≤ D
  · have hw : ¬degree d w ≤ D := fun hw => h ⟨hv,hw⟩
    have hne : v ≠ w := fun he => hw (he ▸ hv)
    simp [truncate, hw, hne]
  · simp [truncate, hv]

private theorem selected (d : Data n) (L : ℕ) (e : Candidate) (ht : 0 < t₀)
    (v w : Fin n) (r : Fin (D+1) × Fin (D+1))
    (hv : degree d v = r.1.val) (hw : degree d w = r.2.val) :
    raw d L e v w = ∑ i : Fin (L+1), scalar e t₀ (r,i) * factor d t₀ (r,i) v w := by
  rw [raw_entry, Fin.sum_univ_succ]
  simp only [scalar, factor, Matrix.of_apply, hv, hw, true_and, ↓reduceIte, Fin.val_zero,
    Fin.val_succ, Nat.succ_ne_zero, paths, ← Fin.sum_univ_eq_sum_range, mul_sum, sum_mul]
  apply congrArg₂ (· + ·)
  · split <;> simp
  · refine sum_congr rfl fun i _ => ?_
    rw [div_pow]
    field_simp

theorem raw_expansion (d : Data n) (D L : ℕ) (e : Candidate) (ht : 0 < t₀) :
    raw d L (truncate D e) = ∑ r : Index D L, scalar e t₀ r • factor d t₀ r := by
  ext v w
  rw [Matrix.sum_apply, Fintype.sum_prod_type]
  simp only [Matrix.smul_apply, smul_eq_mul]
  by_cases h : degree d v ≤ D ∧ degree d w ≤ D
  · let r : Fin (D+1) × Fin (D+1) := (⟨degree d v,by omega⟩, ⟨degree d w,by omega⟩)
    rw [sum_eq_single r]
    · rw [← selected d L e ht v w r rfl rfl]
      simp [raw_entry, truncate, h.1, h.2]
    · intro u _ hu
      have he : ¬ (degree d v = u.1.val ∧ degree d w = u.2.val) :=
        fun he => hu (Prod.ext (Fin.ext he.1.symm) (Fin.ext he.2.symm))
      simp [factor, he]
    · simp
  · rw [outside d L e v w h]
    symm
    apply sum_eq_zero
    intro u _
    have he : ¬(degree d v = u.1.val ∧ degree d w = u.2.val) :=
      fun he => h ⟨by omega, by omega⟩
    simp [factor, he]

end GraphClustering.Path.Basis
end
