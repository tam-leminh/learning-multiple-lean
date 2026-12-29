module

public import LocalMatrix
public import LocalOverlapBase

/-! Off-diagonal overlaps in the squared Frobenius norm of the
finite path statistic require two different paths on the same endpoints. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section

open Matrix Finset GraphClustering.Degree
open scoped Classical

namespace GraphClustering.LocalLaw

variable {n : ℕ} {a b : Atom} {g : Graph n} {f : Place a n} {u : Place b n}

private def marked (a : Atom) (f : Place a n) : Σ a : Atom, Place a n := ⟨a,f⟩

private theorem same_marked (hf : occurs (line a.1) a.2 f g)
    (hu : occurs (line b.1) b.2 u g)
    (h0 : f 0 = u 0) (h1 : f (Fin.last a.1) = u (Fin.last b.1))
    (hd : ¬DifferentPaths f u) : marked a f = marked b u := by
  obtain ⟨j,d⟩ := a
  obtain ⟨k,e⟩ := b
  have hj : j = k := by
    by_contra hn
    exact hd ⟨h0,h1,Or.inl hn⟩
  subst k
  have he : f = u := by
    apply Function.Embedding.ext
    intro i
    by_contra hn
    exact hd ⟨h0,h1,Or.inr ⟨i,i,rfl,hn⟩⟩
  subst u
  have hde : d = e := by
    funext i
    exact Nat.add_left_cancel ((hf.2 i).symm.trans (hu.2 i))
  subst e
  rfl

private def off (a b : Atom) (g : Graph n) (f : Place a n) (u : Place b n) : ℝ :=
  if DifferentPaths f u then
    (if ∀ e ∈ edges (line a.1) f ∪ edges (line b.1) u, g e = true then 1 else 0) else 0

private def mainTerm (w : Atom → ℝ) (a b : Atom) (g : Graph n) (f : Place a n)
    (u : Place b n) : ℝ :=
  if marked a f = marked b u then w a ^ 2 * hit a f g else 0

private def term (w : Atom → ℝ) (a b : Atom) (g : Graph n)
    (f : Place a n) (u : Place b n) : ℝ :=
  w a * (hit a f g * (w b *
    (if u 0 = f 0 ∧ u (Fin.last b.1) = f (Fin.last a.1) then hit b u g else 0)))

private theorem term_le (w : Atom → ℝ) (a b : Atom) (g : Graph n)
    (f : Place a n) (u : Place b n) :
    term w a b g f u ≤ mainTerm w a b g f u + |w a * w b| * off a b g f u := by
  have hm : 0 ≤ mainTerm w a b g f u := by
    unfold mainTerm hit
    split_ifs <;> positivity
  have ho : 0 ≤ |w a * w b| * off a b g f u := by
    unfold off
    split_ifs <;> positivity
  by_cases hf : occurs (line a.1) a.2 f g
  · by_cases hu : occurs (line b.1) b.2 u g
    · by_cases h : u 0 = f 0 ∧ u (Fin.last b.1) = f (Fin.last a.1)
      · simp only [term, ite_eq_left h, hit, ite_eq_left hf, ite_eq_left hu, mul_one, one_mul]
        by_cases hd : DifferentPaths f u
        · have hp : ∀ e ∈ edges (line a.1) f ∪ edges (line b.1) u, g e = true := by
            intro e he
            rcases mem_union.mp he with he | he
            · exact hf.1 e he
            · exact hu.1 e he
          refine le_trans ?_ (le_add_of_nonneg_left hm)
          rw [off, ite_eq_left hd, ite_eq_left hp, mul_one]
          exact le_abs_self _
        · have he := same_marked hf hu h.1.symm h.2.symm hd
          have hab : a = b := congrArg Sigma.fst he
          refine le_trans ?_ (le_add_of_nonneg_right ho)
          rw [mainTerm, ite_eq_left he, hit, ite_eq_left hf, mul_one, sq, hab]
      · simpa [term, h] using add_nonneg hm ho
    · simpa [term, hit, hu] using add_nonneg hm ho
  · simpa [term, hit, hf] using add_nonneg hm ho

private theorem main_sum (w : Atom → ℝ) (a b : Atom) (g : Graph n) :
    (∑ f : Place a n, ∑ u : Place b n, mainTerm w a b g f u) =
      if a = b then w a ^ 2 * ∑ f : Place a n, hit a f g else 0 := by
  by_cases he : a = b
  · subst b
    simp only [mainTerm, marked, Sigma.mk.injEq, heq_eq_eq, true_and, ↓reduceIte,
      Fintype.sum_ite_eq, mul_sum]
  · have hne (f : Place a n) (u : Place b n) : marked a f ≠ marked b u :=
      fun h => he (congrArg Sigma.fst h)
    simp only [mainTerm, ite_eq_right (hne _ _), ite_eq_right he, sum_const_zero]

private theorem directed_sq (s : Finset Atom) (w : Atom → ℝ) (g : Graph n) :
    (∑ i, ∑ k, (directed s w g i k)^2) =
      ∑ a ∈ s, ∑ b ∈ s, ∑ f : Place a n, ∑ u : Place b n, term w a b g f u := by
  simp only [sq]
  rw [directed_pair s w g (directed s w g)]
  apply sum_congr rfl
  intro a _
  simp only [directed, Matrix.of_apply, atomEntry, mul_sum, term]
  exact sum_comm

private theorem symm_sq (s : Finset Atom) (w : Atom → ℝ) (g : Graph n) :
    (localMatrix s w g ^ 2).trace ≤ ∑ i, ∑ k, (directed s w g i k)^2 := by
  let A := directed s w g
  rw [Path.trace_sq _ (localMatrix_symm s w g)]
  calc
    _ ≤ ∑ i, ∑ k, (A i k ^ 2 + A k i ^ 2) / 2 := by
      refine sum_le_sum fun i _ => sum_le_sum fun k _ => ?_
      change ((A i k + A k i) / 2)^2 ≤ _
      linarith only [sq_nonneg (A i k - A k i)]
    _ = _ := by
      simp only [← sum_div, sum_add_distrib]
      rw [sum_comm (f := fun i k => A k i ^ 2), add_self_div_two]

private theorem term_sum_le (w : Atom → ℝ) (a b : Atom) (g : Graph n) :
    (∑ f : Place a n, ∑ u : Place b n, term w a b g f u) / n ≤
      (if a = b then w a ^ 2 * countStat a g else 0) +
      |w a * w b| / n * ∑ f : Place a n, ∑ u : Place b n, off a b g f u := by
  apply (div_le_div_of_nonneg_right (sum_le_sum (s := univ) fun f _ =>
    sum_le_sum (s := univ) fun u _ => term_le w a b g f u) (Nat.cast_nonneg n)).trans_eq
  simp only [sum_add_distrib, ← mul_sum, main_sum, countStat, add_div]
  split <;> ring

theorem localMatrix_trace (s : Finset Atom) (w : Atom → ℝ) (g : Graph n) :
    Path.Z (localMatrix s w g) ≤ (∑ a ∈ s, w a ^ 2 * countStat a g) +
      ∑ a ∈ s, ∑ b ∈ s, |w a * w b| / n *
        ∑ f : Place a n, ∑ u : Place b n, if DifferentPaths f u then
          (if ∀ e ∈ edges (line a.1) f ∪ edges (line b.1) u, g e = true then 1 else 0)
          else 0 := by
  apply (div_le_div_of_nonneg_right (symm_sq s w g) (Nat.cast_nonneg n)).trans
  rw [directed_sq, sum_div, ← sum_add_distrib]
  refine sum_le_sum fun a ha => ?_
  rw [sum_div]
  apply (sum_le_sum (s := s) fun b _ => term_sum_le w a b g).trans_eq
  simp only [sum_add_distrib, sum_ite_eq, ite_eq_left ha, off]

end GraphClustering.LocalLaw
end
