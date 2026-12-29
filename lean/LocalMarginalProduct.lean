module

public import LocalBase

/-! Product-law marginals for local patterns. In particular the simultaneous
edge bound applies to unions of overlapping embedded copies. -/

@[expose] public section
noncomputable section
open Finset GraphClustering.Degree
open scoped Classical
namespace GraphClustering.LocalLaw

variable {ℓ n : ℕ} {η : Param ℓ} {δ R τ : ℝ}

theorem present_exact (p : Edge n → ℝ) (A : Finset (Edge n)) :
    edgeAvg p (fun g => if ∀ e ∈ A, g e = true then 1 else 0) = ∏ e ∈ A, p e := by
  let w (e : Edge n) (b : Bool) := coin (p e) b * (if e ∈ A → b = true then 1 else 0)
  calc
    _ = ∑ g : Graph n, ∏ e, w e (g e) := by
      refine sum_congr rfl fun g _ => ?_
      simp only [w, prod_mul_distrib]
      by_cases h : ∀ e ∈ A, g e = true
      · simp only [ite_eq_left h]
        rw [prod_eq_one (f := fun e => if e ∈ A → g e = true then (1:ℝ) else 0)
          (fun e _ => ite_eq_left (h e))]
      · simp only [ite_eq_right h, mul_zero]
        push Not at h
        obtain ⟨e,he,hg⟩ := h
        symm
        exact mul_eq_zero_of_right _ (prod_eq_zero (mem_univ e) (ite_eq_right (fun hp => hg (hp he))))
    _ = ∏ e, ∑ b, w e b := (Fintype.prod_sum (κ := fun _ => Bool) w).symm
    _ = ∏ e, if e ∈ A then p e else 1 := by
      refine prod_congr rfl fun e _ => ?_
      by_cases he : e ∈ A <;> simp [he, w, coin]
    _ = _ := by rw [← prod_filter]; simp

theorem present_bound_fixed (hδ : 0 < δ) (hη : InBox δ R η) (ht : |τ| ≤ 1)
    (z : Fin n → Label ℓ) (A : Finset (Edge n)) :
    edgeAvg (edgeRate η τ z) (fun g => if ∀ e ∈ A, g e = true then 1 else 0) ≤
      (2 * R ^ 2 / δ / n) ^ A.card := by
  rw [present_exact, ← prod_const]
  exact prod_le_prod₀ (fun e _ => (rate_bounds hδ hη ht z e).1)
    (fun e _ => (rate_bounds hδ hη ht z e).2)

theorem present_bound (hδ : 0 < δ) (hη : InBox δ R η) (ht : |τ| ≤ 1)
    (A : Finset (Edge n)) :
    graphAvg η τ (fun g => if ∀ e ∈ A, g e = true then 1 else 0) ≤
      (2 * R ^ 2 / δ / n) ^ A.card := by
  let c := (2 * R ^ 2 / δ / n) ^ A.card
  calc
    _ ≤ ∑ z : Fin n → Label ℓ, (∏ i, labelWeight η (z i)) * c := by
      exact sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
        (present_bound_fixed hδ hη ht z A)
        (prod_nonneg fun i _ => div_nonneg (hδ.le.trans (hη.weight _)) (by norm_num))
    _ = _ := by
      rw [← sum_mul, product_total (w := fun _ : Fin n => labelWeight η)
        (fun _ => label_total hη), one_mul]

end GraphClustering.LocalLaw
end

