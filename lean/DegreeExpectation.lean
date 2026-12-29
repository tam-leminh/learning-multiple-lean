module

public import DegreeGraph
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp

/-! Appendix N, Lean Lemma 17. Exact distribution of a single degree under the
finite graph law, by integrating the neighbours' labels in its polynomial. -/

@[expose] public section
noncomputable section
namespace GraphClustering.Degree
open Polynomial Finset

variable {ℓ n : ℕ} {η : Param ℓ} {δ R : ℝ}

private def trial (p : ℝ) : ℝ[X] := C p * X + C (1-p)

private theorem trial_coeff (p : ℝ) (m k : ℕ) :
    ((trial p)^m).coeff k = (m.choose k : ℝ) * p^k * (1-p)^(m-k) := by
  rw [trial, add_pow, ← lcoeff_apply, map_sum]
  simp only [lcoeff_apply, mul_pow, ← C_eq_natCast, ← C_pow, coeff_mul_C, coeff_C_mul_X_pow]
  rw [sum_eq_single k]
  · simp only [ite_true]
    ring
  · intro _ _ h
    simp [h.symm]
  · intro h
    rw [Nat.choose_eq_zero_of_lt (not_lt.mp (mt mem_range.mpr h))]
    simp


private def link (η : Param ℓ) (τ : ℝ) (n : ℕ) (u v : Label ℓ) : ℝ :=
  η.2 u.1 * η.2 v.1 * (if u.2 = v.2 then 1+τ else 1-τ) / (mean η * n)

private theorem link_swap (τ : ℝ) (u v : Label ℓ) :
    link η τ n u v = link η τ n v u := by
  rw [link, link, mul_comm (η.2 u.1)]
  by_cases h : u.2 = v.2
  · simp [h]
  · simp [h, Ne.symm h]

private theorem edge_product (τ : ℝ) (x : Fin n → Label ℓ) (i : Fin n) :
    ∑ g : Graph n, C (∏ e, coin (edgeRate η τ x e) (g e)) * X^(degree g i) =
      ∏ e : Edge n, if e.1 < e.2 ∧ (e.1 = i ∨ e.2 = i) then
        trial (link η τ n (x e.1) (x e.2)) else 1 := by
  let F (e : Edge n) (b : Bool) : ℝ[X] :=
    C (coin (edgeRate η τ x e) b) * X^(if (e.1 = i ∨ e.2 = i) ∧ b = true then 1 else 0 : ℕ)
  calc
    _ = ∑ g : Graph n, ∏ e : Edge n, F e (g e) := by
      simp only [F, degree, map_prod, prod_mul_distrib, prod_pow_eq_pow_sum]
    _ = ∏ e : Edge n, ∑ b, F e b := (Fintype.prod_sum (κ := fun _ => Bool) F).symm
    _ = _ := by
      apply prod_congr rfl
      rintro ⟨j,k⟩ _
      by_cases hj : j < k <;> by_cases hi : j = i ∨ k = i <;>
        simp [F, coin, edgeRate, hj, hi, trial, link]

private theorem star_product (τ : ℝ) (x : Fin n → Label ℓ) (i : Fin n) :
    (∏ e : Edge n, if e.1 < e.2 ∧ (e.1 = i ∨ e.2 = i) then
        trial (link η τ n (x e.1) (x e.2)) else 1) =
    ∏ j ∈ univ.erase i, trial (link η τ n (x i) (x j)) := by
  rw [← prod_filter]
  symm
  refine prod_bij (fun j _ => if i < j then (i,j) else (j,i)) ?_ ?_ ?_ ?_
  · intro j hj
    have h := (mem_erase.mp hj).1
    split
    · simp_all
    · simp [show j < i by omega]
  · intro j hj k hk he
    have h := (mem_erase.mp hj).1
    split_ifs at he <;> simp_all
  · rintro ⟨j,k⟩ hjk
    simp only [mem_filter, mem_univ, true_and] at hjk
    obtain ⟨h, rfl | rfl⟩ := hjk
    · exact ⟨k, by simp [h.ne'], ite_eq_left h⟩
    · exact ⟨j, by simp [h.ne], ite_eq_right h.not_gt⟩
  · intro j _
    split
    · rfl
    · exact congrArg trial (link_swap τ (x i) (x j))


/-- Fix the centre label u using an indicator and integrate all remaining
labels in the product. -/
private theorem sum_star {T α : Type*} [CommSemiring T] [Fintype α] [DecidableEq α]
    (w : α → T) (f : α → α → T) (i : Fin n) :
    ∑ x : Fin n → α, (∏ j, w (x j)) * (∏ j ∈ univ.erase i, f (x i) (x j)) =
      ∑ u, w u * (∑ v, w v * f u v)^(n-1) := by
  let g (u : α) (j : Fin n) (v : α) := if j = i then (if v = u then w v else 0)
    else w v * f u v
  have hg (u : α) (x : Fin n → α) :
      ∏ j, g u j (x j) =
      if x i = u then (∏ j, w (x j)) * (∏ j ∈ univ.erase i, f (x i) (x j)) else 0 := by
    rw [← mul_prod_erase univ (fun j => g u j (x j)) (mem_univ i),
        ← mul_prod_erase univ (fun j => w (x j)) (mem_univ i)]
    by_cases h : x i = u
    · subst u
      simp only [g, ite_true, mul_assoc, ← prod_mul_distrib]
      apply congrArg (_ * ·)
      apply prod_congr rfl
      intro j hj
      simp [(mem_erase.mp hj).1]
    · simp [g, h]
  calc
    _ = ∑ x : Fin n → α, ∑ u, ∏ j, g u j (x j) := by simp [hg]
    _ = ∑ u, ∏ j, ∑ v, g u j v := by
      rw [sum_comm]
      exact sum_congr rfl fun u _ => (Fintype.prod_sum (κ := fun _ => α) (g u)).symm
    _ = _ := by
      apply sum_congr rfl
      intro u _
      rw [← mul_prod_erase univ (fun j => ∑ v, g u j v) (mem_univ i)]
      have hprod : (∏ j ∈ univ.erase i, ∑ v, g u j v) =
          ∏ _j ∈ univ.erase i, ∑ v, w v * f u v := by
        apply prod_congr rfl
        intro j hj
        simp [g, (mem_erase.mp hj).1]
      rw [hprod, prod_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
      simp [g]


private theorem mean_ne_zero (hδ : 0 < δ) (hη : InBox δ R η) : mean η ≠ 0 := by
  have h := sum_le_sum (s := univ) fun j _ =>
    mul_le_mul_of_nonneg_left (hη.rate j) (hδ.le.trans (hη.weight j))
  rw [← sum_mul, hη.total, one_mul] at h
  exact (hδ.trans_le h).ne'

private theorem sum_trial {α : Type*} [Fintype α] (w p : α → ℝ) (h : ∑ i, w i = 1) :
    (∑ i, C (w i) * trial (p i)) = trial (∑ i, w i * p i) := by
  simp only [trial, mul_add, ← mul_assoc, ← map_mul, sum_add_distrib, ← sum_mul,
    ← map_sum, mul_sub, mul_one, sum_sub_distrib, h]

private theorem mean_trial (hδ : 0 < δ) (hη : InBox δ R η)
    (τ : ℝ) (u : Label ℓ) :
    (∑ v : Label ℓ, C (labelWeight η v) * trial (link η τ n u v)) =
    trial (η.2 u.1 / n) := by
  have hw : ∑ v, labelWeight η v = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, labelWeight, add_halves, hη.total]
  rw [sum_trial _ _ hw]
  apply congrArg trial
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ j, (η.1 j * η.2 j) * (η.2 u.1 / (mean η * n)) := by
      apply sum_congr rfl
      intro j _
      cases h : u.2 <;> simp [labelWeight, link, h] <;> ring
    _ = _ := by
      rw [← sum_mul]
      change mean η * _ = _
      have h := mean_ne_zero hδ hη
      rw [← mul_div_assoc, mul_div_mul_left _ _ h]


private theorem degree_pgf (hδ : 0 < δ) (hη : InBox δ R η) (τ : ℝ) (i : Fin n) :
    (∑ x : Fin n → Label ℓ, C (∏ j, labelWeight η (x j)) *
      ∑ g : Graph n, C (∏ e, coin (edgeRate η τ x e) (g e)) * X^(degree g i)) =
    ∑ j, C (η.1 j) * (trial (η.2 j / n))^(n-1) := by
  simp only [edge_product, star_product]
  simp only [map_prod]
  rw [sum_star (fun v => C (labelWeight η v))
    (fun u v => trial (link η τ n u v)) i]
  simp only [mean_trial hδ hη]
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro j _
  rw [Fintype.sum_bool]
  simp only [labelWeight, ← add_mul, ← map_add, add_halves]

/-- Each vertex has the mixture of binomial degree laws (Appendix N, Step 2).
The fair signs cancel the interaction parameter after averaging. -/
theorem graph_degree_mass (hδ : 0 < δ) (hη : InBox δ R η) (τ : ℝ)
    (i : Fin n) (k : ℕ) :
    graphAvg η τ (fun g => if degree g i = k then 1 else 0) =
    ∑ j, η.1 j * (((n-1).choose k : ℝ) * (η.2 j/n)^k * (1-η.2 j/n)^(n-1-k)) := by
  have h := congrArg (fun p : ℝ[X] => p.coeff k) (degree_pgf hδ hη τ i)
  simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow, trial_coeff] at h
  simpa only [graphAvg, edgeAvg, eq_comm (a := k)] using h


/-- Exact mean of the frequency of degree k for every positive sample size. -/
theorem graph_freq_mean (hδ : 0 < δ) (hη : InBox δ R η) (τ : ℝ)
    (hn : 0 < n) (k : ℕ) :
    graphAvg (n:=n) η τ (freq k) =
    ∑ j, η.1 j * (((n-1).choose k : ℝ) * (η.2 j/n)^k * (1-η.2 j/n)^(n-1-k)) := by
  calc
    _ = (∑ i : Fin n, graphAvg η τ (fun g => if degree g i = k then 1 else 0)) / n := by
      unfold graphAvg edgeAvg freq
      simp only [div_eq_mul_inv, ← mul_assoc, ← sum_mul]
      congr 1
      rw [sum_comm (s := (univ : Finset (Fin n)))]
      apply sum_congr rfl
      intro x _
      rw [← mul_sum, sum_comm (s := (univ : Finset (Fin n)))]
      simp only [mul_sum]
    _ = _ := by
      simp only [graph_degree_mass hδ hη, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_div_cancel_left₀ _ (by exact_mod_cast hn.ne')

end GraphClustering.Degree
end
