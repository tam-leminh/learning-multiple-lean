module

public import PathMatrixGraph
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-! Appendix N, Step 2. Removing a vertex changes the degrees along an
avoiding path only through the incident edges at the marked vertices. -/

@[expose] public section
noncomputable section
namespace GraphClustering.Path
open Finset

variable {ι : Type*} [DecidableEq ι]

/-- Mixed forward difference of a function of the set of raised coordinates. -/
def forwardDiff (f : Finset ι → ℝ) (s : Finset ι) : ℝ :=
  ∑ t ∈ s.powerset, (-1 : ℝ) ^ (s.card - t.card) * f t

theorem forwardDiff_insert (f : Finset ι → ℝ) {i : ι} {s : Finset ι} (hi : i ∉ s) :
    forwardDiff f (insert i s) =
      forwardDiff (fun t => f (insert i t) - f t) s := by
  unfold forwardDiff
  rw [sum_powerset_insert hi, ← sum_add_distrib]
  apply sum_congr rfl
  intro t ht
  have h := mem_powerset.mp ht
  have hc := card_le_card h
  rw [card_insert_of_notMem hi, card_insert_of_notMem (notMem_mono h hi),
    show s.card + 1 - (t.card + 1) = s.card - t.card by omega,
    show s.card + 1 - t.card = s.card - t.card + 1 by omega, pow_succ]
  ring

theorem diff_expansion (f : Finset ι → ℝ) (a : ι → Bool) (s : Finset ι) :
    f (s.filter (fun v => a v = true)) =
      ∑ t ∈ s.powerset, (∏ v ∈ t, bit (a v)) * forwardDiff f t := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp [forwardDiff]
  | @insert i s hi ih =>
    rw [sum_powerset_insert hi, ← ih f, filter_insert]
    have hnew :
        (∑ t ∈ s.powerset, (∏ v ∈ insert i t, bit (a v)) * forwardDiff f (insert i t)) =
          bit (a i) * (f (insert i (s.filter (fun v => a v = true))) -
            f (s.filter (fun v => a v = true))) := by
      have h := ih (fun t => f (insert i t) - f t)
      rw [h, mul_sum]
      apply sum_congr rfl
      intro t ht
      have hit := notMem_mono (mem_powerset.mp ht) hi
      rw [prod_insert hit, forwardDiff_insert f hit, mul_assoc]
    rw [hnew]
    cases ha : a i <;> simp [bit]

omit [DecidableEq ι] in
theorem forwardDiff_bound (f : Finset ι → ℝ) {C : ℝ}
    (h : ∀ t, |f t| ≤ C) (s : Finset ι) :
    |forwardDiff f s| ≤ 2 ^ s.card * C := by
  unfold forwardDiff
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (b := ∑ _t ∈ s.powerset, C)
  · exact sum_le_sum fun t _ => by simpa [abs_mul, abs_pow] using h t
  · simp [nsmul_eq_mul]

variable {n : ℕ}

def deleteVertex (g : Degree.Graph n) (i : Fin n) : Degree.Graph n :=
  fun e => if e.1 = i ∨ e.2 = i then false else g e

def adjacent (g : Degree.Graph n) (i v : Fin n) : Bool := g (v,i) || g (i,v)

theorem deleted_degree {g : Degree.Graph n} (hg : Upper g) {i v : Fin n} (hv : v ≠ i) :
    Degree.degree g v = Degree.degree (deleteVertex g i) v +
      if adjacent g i v then 1 else 0 := by
  have hsum : ∀ e : Degree.Edge n,
      (if (e.1 = v ∨ e.2 = v) ∧ g e = true then 1 else 0 : ℕ) =
      (if (e.1 = v ∨ e.2 = v) ∧ deleteVertex g i e = true then 1 else 0) +
      ((if e = (v,i) ∧ g (v,i) = true then 1 else 0) +
       (if e = (i,v) ∧ g (i,v) = true then 1 else 0)) := by
    rintro ⟨j,k⟩
    simp only [deleteVertex, Prod.mk.injEq]
    grind
  unfold Degree.degree
  simp_rw [hsum, sum_add_distrib]
  simp only [ite_and, sum_ite_eq', mem_univ, ite_true, Nat.add_left_cancel_iff]
  unfold adjacent
  cases hv' : g (v,i) <;> cases hi' : g (i,v) <;> simp
  exact (not_lt.mpr (hg v i hv').le (hg i v hi')).elim

/-- Equation (42) on the set I of distinct marked vertices of any walk
avoiding i. The function can depend jointly on all marked degrees. -/
theorem deletion_difference {g : Degree.Graph n} (hg : Upper g) (i : Fin n)
    (I : Finset (Fin n)) (hi : i ∉ I) (f : (I → ℕ) → ℝ) :
    let d := fun v : I => Degree.degree (deleteVertex g i) v
    let F := fun t : Finset (Fin n) => f (fun v : I => d v + if v.val ∈ t then 1 else 0)
    f (fun v => Degree.degree g v) - f d =
      ∑ t ∈ I.powerset.erase ∅, (∏ v ∈ t, bit (adjacent g i v)) * forwardDiff F t := by
  intro d F
  have hchange : f (fun v => Degree.degree g v) =
      F (I.filter (fun v => adjacent g i v = true)) := by
    unfold F
    apply congrArg f
    funext v
    rw [deleted_degree hg (show v.val ≠ i from fun h => hi (h ▸ v.property))]
    simp only [d, mem_filter, v.property, true_and]
  rw [hchange, diff_expansion F (adjacent g i) I, ← add_sum_erase _ _ (show ∅ ∈ I.powerset by simp)]
  simp [show forwardDiff F ∅ = f d by simp [forwardDiff, F]]

end GraphClustering.Path
end
