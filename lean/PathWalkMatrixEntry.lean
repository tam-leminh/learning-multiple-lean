module

public import PathWalkMatrixChain

/-! Entrywise path expansions for all three matrix families. The common
formula includes paths of length zero and permits an avoidance condition. -/

@[expose] public section
noncomputable section
namespace GraphClustering.Path.Walk
open Finset
open scoped Classical

variable {n L j D : ℕ}

private def slice (A : Mat n) (P : ∀ k : ℕ, (Fin (k+1) → Fin n) → Prop)
    (v w : Fin n) (k : ℕ) : ℝ :=
  ∑ p : Fin (k+1) → Fin n, if (Function.Injective p ∧ p 0 = v ∧ p (Fin.last k) = w) ∧
    P k p then product A p else 0

private theorem slice_zero (A : Mat n) (P : ∀ k : ℕ, (Fin (k+1) → Fin n) → Prop)
    (v w : Fin n) :
    slice A P v w 0 = if v = w ∧ P 0 (fun _ => v) then 1 else 0 := by
  rw [slice, sum_eq_single (fun _ => v)]
  · have h : Function.Injective (fun _ : Fin 1 => v) := fun _ _ _ => Subsingleton.elim _ _
    simp [h, product]
  · intro p _ hp
    exact ite_eq_right fun h => hp (funext fun i => (congrArg p (Fin.ext (by omega : i.val = (0 : Fin 1).val))).trans h.1.2.1)
  · simp

private theorem slice_embed (A : Mat n) (P : ∀ k : ℕ, (Fin (k+1) → Fin n) → Prop)
    (v w : Fin n) (k : ℕ) :
    slice A P v w k = ∑ p : Fin (k+1) ↪ Fin n,
      if (p 0 = v ∧ p (Fin.last k) = w) ∧ P k p then product A p else 0 := by
  let Y := Fin (k+1) → Fin n
  let e : {p : Y // Function.Injective p} ≃ (Fin (k+1) ↪ Fin n) :=
    ⟨fun f => ⟨f.val,f.property⟩, fun f => ⟨f,f.injective⟩, fun _ => rfl, fun _ => rfl⟩
  unfold slice
  rw [← Fintype.sum_subtype_add_sum_subtype (fun p : Y => Function.Injective p), ← e.sum_comp]
  refine (congrArg₂ (· + ·) ?_ ?_).trans (add_zero _)
  · refine sum_congr rfl fun p _ => ?_
    simp only [p.property, true_and]
    rfl
  · exact sum_eq_zero fun p _ => ite_eq_right (fun h => p.property h.1.1)

private theorem entry_segments (A : Mat n) (t : ℝ)
    (B : Fin (L+1) → Fin n → Fin n → ℝ) (P : ∀ k : ℕ, (Fin (k+1) → Fin n) → Prop)
    (v w : Fin n) :
    (∑ s : Seg n L, entry (start s) (stop s)
      ((if P s.1.val s.2 then B s.1 (start s) (stop s) else 0) *
        (t ^ s.1.val * product A s.2))) v w =
      ∑ q : Fin (L+1), B q v w * (t ^ q.val * slice A P v w q.val) := by
  rw [Matrix.sum_apply, Fintype.sum_sigma]
  refine sum_congr rfl fun q _ => ?_
  rw [slice_embed, mul_sum, mul_sum]
  refine sum_congr rfl fun p _ => ?_
  simp only [entry, Matrix.of_apply, start, stop]
  by_cases h : p 0 = v ∧ p (Fin.last q.val) = w
  · by_cases hp : P q.val p <;> simp [h.1, h.2, hp]
  · simp [h]

private theorem slice_all (A : Mat n) (v w : Fin n) (k : ℕ) :
    slice A (fun _ _ => True) v w k = coefficient A k v w := by
  simp only [slice, coefficient, and_true]

theorem raw_segments (d : Data n) (L : ℕ) (e : Candidate) :
    raw d L e = ∑ s : Seg n L, entry (start s) (stop s)
      (coeff (degree d) e s * (e.t ^ s.1.val * product (centered d) s.2)) := by
  let B (q : Fin (L+1)) (v w : Fin n) :=
    if q.val = 0 then e.g (degree d v) else e.h (degree d v) * e.h (degree d w)
  ext v w
  have hs := entry_segments (centered d) e.t B (fun _ _ => True) v w
  simp only [ite_true] at hs
  refine Eq.trans ?_ hs.symm
  rw [Fin.sum_univ_succ, raw_entry]
  simp only [Fin.val_zero, slice_zero]
  simp only [B, Fin.val_zero, ite_true, and_true, pow_zero, one_mul, Fin.val_succ,
    Nat.succ_ne_zero, ite_false, slice_all, paths, Matrix.of_apply, ← Fin.sum_univ_eq_sum_range]
  refine congrArg₂ (· + ·) ?_ ?_
  · split <;> simp
  · rw [mul_sum, sum_mul]
    exact sum_congr rfl fun _ _ => by ring

private theorem fixed_segments (A : Mat n) (d : Fin n → ℕ) (t : ℝ)
    (r : Basis.Index D L) (P : ∀ k : ℕ, (Fin (k+1) → Fin n) → Prop) (v w : Fin n) :
    (∑ s : Seg n L, entry (start s) (stop s)
      ((if P s.1.val s.2 then flag d r s else 0) *
        (t ^ s.1.val * product A s.2))) v w =
    if d v = r.1.1.val ∧ d w = r.1.2.val then t ^ r.2.val * slice A P v w r.2.val else 0 := by
  let B (q : Fin (L+1)) (v w : Fin n) : ℝ :=
    if q = r.2 ∧ d v = r.1.1.val ∧ d w = r.1.2.val then 1 else 0
  refine (entry_segments A t B P v w).trans ?_
  rw [sum_eq_single r.2]
  · simp [B, ite_mul]
  · intro q _ h
    simp [B,h]
  · simp

theorem factor_segments (d : Data n) (t : ℝ) (r : Basis.Index D L) :
    Basis.factor d t r = ∑ s : Seg n L, entry (start s) (stop s)
      (flag (degree d) r s * (t ^ s.1.val * product (centered d) s.2)) := by
  ext v w
  have hs := fixed_segments (centered d) (degree d) t r (fun _ _ => True) v w
  simp only [ite_true] at hs
  rw [hs, Basis.factor, Matrix.of_apply]
  by_cases hz : r.2.val = 0
  · simp [hz, slice_zero]
  · simp only [ite_eq_right hz, slice_all]

theorem partFactorAt_segments (A : Mat n) (d : Fin n → ℕ) (t : ℝ) (i : Fin n)
    (r : Basis.Index D L) :
    Basis.partFactorAt A d t i r true = ∑ s : Seg n L, entry (start s) (stop s)
      ((if hit s i then 0 else flag d r s) * (t ^ s.1.val * product A s.2)) := by
  ext v w
  have hs := fixed_segments A d t r (fun _ p => ¬∃ j, p j = i) v w
  refine Eq.trans ?_ (hs.symm.trans ?_)
  swap
  · rw [Matrix.sum_apply, Matrix.sum_apply]
    refine sum_congr rfl fun s _ => ?_
    unfold hit
    by_cases h : ∃ j, s.2 j = i
    · simp only [ite_eq_left h, ite_eq_right (not_not.mpr h)]
    · simp only [ite_eq_right h, ite_eq_left h]
  rw [Basis.partFactorAt, Matrix.of_apply]
  by_cases hz : r.2.val = 0
  · simp [hz, slice_zero]
  · simp only [ite_eq_right hz, slice, not_exists, decide_eq_true_eq, ne_eq]

end GraphClustering.Path.Walk
end
