module

public import CycleMultiHermite
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-! Expand a shifted Wick monomial over the subsets of its labelled
positions which receive noise, including repeated matrix entries. -/

@[expose] public section
open Finset
namespace GraphClustering.Cycle.Multi
noncomputable section

variable {α β : Type*} [DecidableEq α] [DecidableEq β] [Fintype β]

def degree (w : α → β) (s : Finset α) (b : β) : ℕ :=
  (s.filter (fun a => w a = b)).card

def W (w : α → β) (s : Finset α) (z : β → ℝ) : ℝ :=
  ∏ b, He (degree w s b) (z b)

private theorem deriv_W (w : α → β) {a : α} {s : Finset α} (ha : a ∉ s)
    (z : β → ℝ) :
    HasDerivAt (fun x : ℝ => W w s (Function.update z (w a) x))
      (z (w a) * W w s z - W w (insert a s) z) (z (w a)) := by
  let b := w a
  let c := ∏ t ∈ univ.erase b, He (degree w s t) (z t)
  have h1 (x : ℝ) : W w s (Function.update z (w a) x) =
      He (degree w s b) x * c := by
    rw [W, ← mul_prod_erase _ _ (mem_univ b), show w a = b from rfl, Function.update_self]
    exact congrArg (_ * ·) (prod_congr rfl fun j hj => by
      rw [Function.update_of_ne (mem_erase.mp hj).1])
  have h2 : W w (insert a s) z = He (degree w s b + 1) (z b) * c := by
    have he : degree w (insert a s) b = degree w s b + 1 := by
      simp [degree, filter_insert, b, ha]
    rw [W, ← mul_prod_erase _ _ (mem_univ b), he]
    exact congrArg (_ * ·) (prod_congr rfl fun j hj => by
      simp [degree, filter_insert, show w a ≠ j from Ne.symm (mem_erase.mp hj).1])
  have h3 := h1 (z (w a))
  rw [Function.update_eq_self] at h3
  simp only [h1, h2, h3]
  convert! (deriv_he (degree w s b) (z b)).mul_const c using 1
  unfold b
  ring

/-- Each unused position contributes its corresponding shift. -/
theorem W_shift (w : α → β) (s : Finset α) (z m : β → ℝ) :
    W w s (z + m) =
      ∑ t ∈ s.powerset, (∏ a ∈ s \ t, m (w a)) * W w t z := by
  induction s using Finset.induction_on generalizing z with
  | empty => simp [W, degree, He]
  | @insert a s ha ih =>
    let b := w a
    let c (t : Finset α) := ∏ i ∈ s \ t, m (w i)
    have he (x : ℝ) : Function.update z b x + m =
        Function.update (z + m) b (x + m b) := by
      ext i
      by_cases hi : i = b
      · subst i; simp
      · simp [hi]
    have hleft := (deriv_W w ha (z + m)).comp (z b) ((hasDerivAt_id' (z b)).add_const (m b))
    have hright := HasDerivAt.fun_sum (u := s.powerset)
      (A := fun t x => c t * W w t (Function.update z b x))
      (A' := fun t => c t * (z b * W w t z - W w (insert a t) z))
      (fun t ht => (deriv_W w (notMem_mono (mem_powerset.mp ht) ha) z).const_mul (c t))
    have heq : (fun x => ∑ t ∈ s.powerset, c t * W w t (Function.update z b x)) =
        (fun x => W w s (Function.update (z+m) b (x + m b))) := by
      ext x
      rw [← he, ih]
    rw [heq] at hright
    have h := hright.unique hleft
    rw [Pi.add_apply, mul_one, ih] at h
    rw [sum_powerset_insert ha, ← sum_add_distrib]
    have hh : W w (insert a s) (z + m) =
        (z b + m b) * (∑ t ∈ s.powerset, c t * W w t z) -
        ∑ t ∈ s.powerset, c t * (z b * W w t z - W w (insert a t) z) :=
      by rw [h]; exact (sub_sub_cancel _ _).symm
    rw [hh, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun t ht => ?_
    have hat := notMem_mono (mem_powerset.mp ht) ha
    have hx : insert a s \ t = insert a (s \ t) := by
      ext j
      by_cases hj : j = a <;> simp [hj, hat]
    have hy : insert a s \ insert a t = s \ t := by
      ext j
      by_cases hj : j = a <;> simp [hj, ha]
    rw [hx, hy, prod_insert (by simp [ha])]
    unfold c b
    ring

end
end GraphClustering.Cycle.Multi
