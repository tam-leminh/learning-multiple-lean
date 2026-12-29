module

public import DegreeForward
public import Mathlib.Order.Preorder.Finite
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp

/-! Appendix N, (33). Quantitative inversion of the degree probabilities.
Test the moment difference against products of linear factors. This gives
an explicit bound without invoking the inverse function theorem. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section

namespace GraphClustering.Degree

open Finset

variable {ℓ : ℕ} {δ R : ℝ}

/-- Moment of order k after multiplying by a polynomial with roots r. -/
private def probe {ι : Type*} (η : Param ℓ) (r : ι → ℝ) (s : Finset ι) (k : ℕ) : ℝ :=
  ∑ i, (η.1 i * Real.exp (-η.2 i)) * (η.2 i)^k * ∏ j ∈ s, (η.2 i - r j)

private lemma probe_empty {ι : Type*} (η : Param ℓ) (r : ι → ℝ) (k : ℕ) :
    probe η r ∅ k = (k.factorial : ℝ) * mass η k := by
  unfold probe mass phi
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have hk := Nat.factorial_pos k
  simp only [prod_empty, mul_one]
  field_simp

private lemma probe_insert {ι : Type*} [DecidableEq ι] (η : Param ℓ) (r : ι → ℝ)
    {s : Finset ι} {j : ι} (hj : j ∉ s) (k : ℕ) :
    probe η r (insert j s) k = probe η r s (k+1) - r j * probe η r s k := by
  unfold probe
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [prod_insert hj, pow_succ]
  ring

/-- Each additional linear factor multiplies the moment error by at most 1 + R. -/
private lemma probe_bound {ι : Type*} (η η' : Param ℓ) (r : ι → ℝ)
    (hR : 0 ≤ R) (hr : ∀ j, |r j| ≤ R)
    (s : Finset ι) (k : ℕ) (h : s.card + k < 2*ℓ) :
    |probe η r s k - probe η' r s k| ≤
      (1+R)^s.card * ((2*ℓ).factorial : ℝ) * dist (first η) (first η') := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty =>
    simp only [card_empty, zero_add] at h
    rw [probe_empty, probe_empty, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
      card_empty, pow_zero, one_mul]
    refine mul_le_mul (Nat.cast_le.mpr (Nat.factorial_le h.le)) ?_
      (abs_nonneg _) (Nat.cast_nonneg _)
    exact (Real.dist_eq _ _).symm.le.trans
      (dist_le_pi_dist (first η) (first η') ⟨k,h⟩)
  | @insert j s hj ih =>
    rw [card_insert_of_notMem hj] at h ⊢
    rw [probe_insert η r hj, probe_insert η' r hj]
    rw [show ∀ u v w z : ℝ, u - r j*v - (w - r j*z) = (u - w) - r j*(v - z) from
      fun _ _ _ _ => by ring]
    apply (abs_sub _ _).trans
    rw [abs_mul]
    apply (add_le_add (ih (k+1) (by omega))
      (mul_le_mul (hr j) (ih k (by omega)) (abs_nonneg _) hR)).trans
    rw [pow_succ]
    exact le_of_eq (by ring)

private def bound (ℓ : ℕ) (R : ℝ) : ℝ := (1+R)^(2*ℓ) * ((2*ℓ).factorial : ℝ)

private lemma bound_pos (ℓ : ℕ) (hR : 0 ≤ R) : 0 < bound ℓ R := by
  unfold bound
  have := Nat.factorial_pos (2*ℓ)
  positivity

private lemma probe_zero {ι : Type*} (η η' : Param ℓ) (r : ι → ℝ)
    (hR : 0 ≤ R) (hr : ∀ j, |r j| ≤ R)
    (s : Finset ι) (h : s.card < 2*ℓ) :
    |probe η r s 0 - probe η' r s 0| ≤ bound ℓ R * dist (first η) (first η') := by
  apply (probe_bound η η' r hR hr s 0 h).trans
  unfold bound
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (le_add_of_nonneg_right hR) h.le) (Nat.cast_nonneg _)) dist_nonneg

private lemma rate_sep {η : Param ℓ} (hη : InBox δ R η) {i j : Fin ℓ} (hne : i ≠ j) :
    δ ≤ |η.2 i - η.2 j| := by
  rcases lt_or_gt_of_ne hne with hij | hji
  · linarith only [hη.gap i j hij, neg_le_abs (η.2 i - η.2 j)]
  · linarith only [hη.gap j i hji, le_abs_self (η.2 i - η.2 j)]

private lemma product_lower {y : Fin ℓ → ℝ} {x t : ℝ} {i : Fin ℓ} (ht : 0 ≤ t)
    (h : ∀ j, j ≠ i → t ≤ |x - y j|) :
    t^(ℓ-1) ≤ |∏ j ∈ univ.erase i, (x - y j)| := by
  rw [Finset.abs_prod]
  have hp : (∏ _j ∈ univ.erase i, t) ≤ ∏ j ∈ univ.erase i, |x - y j| :=
    prod_le_prod₀ (fun _ _ => ht) (fun j hj => h j (mem_erase.mp hj).1)
  simpa using hp

private lemma probe_single {ι : Type*} (η : Param ℓ) (r : ι → ℝ) (s : Finset ι)
    (i : Fin ℓ) (hr : ∀ k, k ≠ i → ∃ j ∈ s, r j = η.2 k) :
    probe η r s 0 = η.1 i * Real.exp (-η.2 i) * ∏ j ∈ s, (η.2 i - r j) := by
  unfold probe
  rw [sum_eq_single_of_mem i (mem_univ _), pow_zero, mul_one]
  intro k _ hk
  obtain ⟨j, hj, hj'⟩ := hr k hk
  rw [prod_eq_zero hj (show η.2 k - r j = 0 by rw [hj', sub_self]), mul_zero]

private lemma rate_abs {η : Param ℓ} (hδ : 0 < δ) (hη : InBox δ R η) (i : Fin ℓ) :
    |η.2 i| ≤ R := by
  rw [abs_of_nonneg (hδ.le.trans (hη.rate i))]
  exact hη.rate_le i

/-- Annihilate every atom of η' and all but the i-th atom of η. -/
private lemma cross_probe {η η' : Param ℓ} (hδ : 0 < δ) (hR : δ ≤ R)
    (hη : InBox δ R η) (hη' : InBox δ R η') (i : Fin ℓ) :
    |η.1 i * Real.exp (-η.2 i) * ((∏ j ∈ univ.erase i, (η.2 i - η.2 j)) *
      ∏ j, (η.2 i - η'.2 j))| ≤ bound ℓ R * dist (first η) (first η') := by
  let r : Fin ℓ ⊕ Fin ℓ → ℝ := Sum.elim η.2 η'.2
  let s := (univ.erase i).disjSum (univ : Finset (Fin ℓ))
  have hr (j) : |r j| ≤ R := by
    cases j with
    | inl j => exact rate_abs hδ hη j
    | inr j => exact rate_abs hδ hη' j
  have hs : s.card < 2*ℓ := by
    simp only [s, card_disjSum, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
    have hi := i.isLt
    omega
  have h := probe_zero η η' r (hδ.le.trans hR) hr s hs
  have hp : probe η' r s 0 = 0 := by
    apply sum_eq_zero
    intro k _
    have hk : Sum.inr k ∈ s := by simp [s]
    rw [prod_eq_zero hk (show η'.2 k - r (Sum.inr k) = 0 from sub_self _), mul_zero]
  rw [hp, sub_zero, probe_single η r s i] at h
  · simpa [s, r, prod_disjSum] using h
  · exact fun k hk => ⟨Sum.inl k, by simp [s, hk], rfl⟩

private def localRate (ℓ : ℕ) (δ R : ℝ) : ℝ :=
  bound ℓ R / (δ * Real.exp (-R) * (δ^(ℓ-1) * (δ/2)^(ℓ-1)))

/-- Except for a nearest atom, all distances to the second support are at
least δ/2. Dividing out those factors controls the nearest distance. -/
private lemma rate_nearest {η η' : Param ℓ} (hδ : 0 < δ) (hR : δ ≤ R)
    (hη : InBox δ R η) (hη' : InBox δ R η') (i : Fin ℓ) :
    ∃ j : Fin ℓ, |η.2 i - η'.2 j| ≤ localRate ℓ δ R * dist (first η) (first η') := by
  obtain ⟨j, hj, hmin⟩ := exists_min_image univ (fun k => |η.2 i - η'.2 k|) ⟨i, mem_univ i⟩
  have hsep (k : Fin ℓ) (hk : k ≠ j) : δ/2 ≤ |η.2 i - η'.2 k| := by
    have h := (rate_sep hη' hk.symm).trans (abs_sub_le _ (η.2 i) _)
    rw [abs_sub_comm (η'.2 j)] at h
    linarith only [h, hmin k (mem_univ k)]
  have hw := hδ.le.trans (hη.weight i)
  have hv : δ * Real.exp (-R) ≤ η.1 i * Real.exp (-η.2 i) :=
    mul_le_mul (hη.weight i) (Real.exp_le_exp.mpr (neg_le_neg (hη.rate_le i)))
      (Real.exp_pos _).le hw
  have hy := product_lower (i := i) (y := η.2) (x := η.2 i) hδ.le
    (fun _ hne => rate_sep hη hne.symm)
  have hz := product_lower (i := j) (y := η'.2) (x := η.2 i) (by positivity : 0 ≤ δ/2) hsep
  have h := cross_probe hδ hR hη hη' i
  rw [← prod_erase_mul _ _ hj, abs_mul, abs_of_nonneg (by positivity : 0 ≤ η.1 i *
    Real.exp (-η.2 i)), abs_mul, abs_mul, ← mul_assoc _ _ |η.2 i - η'.2 j|,
    ← mul_assoc _ _ |η.2 i - η'.2 j|] at h
  refine ⟨j, ?_⟩
  unfold localRate
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm]
  apply le_trans _ h
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul hv (mul_le_mul hy hz (by positivity) (abs_nonneg _))
      (by positivity) (by positivity)) (abs_nonneg _)

/-- A matching within half the gap preserves the order. For larger
errors, use the diameter bound instead. -/
private lemma rate_inverse (ℓ : ℕ) (hδ : 0 < δ) (hR : δ ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ η η' : Param ℓ, InBox δ R η → InBox δ R η' →
      dist η.2 η'.2 ≤ C * dist (first η) (first η') := by
  have hR0 := hδ.trans_le hR
  have hL : 0 < localRate ℓ δ R := by
    unfold localRate
    have := bound_pos ℓ hR0.le
    positivity
  refine ⟨(1+R/(δ/2)) * localRate ℓ δ R, by positivity, ?_⟩
  intro η η' hη hη'
  rw [mul_assoc]
  let e := localRate ℓ δ R * dist (first η) (first η')
  have he : 0 ≤ e := mul_nonneg hL.le dist_nonneg
  change dist η.2 η'.2 ≤ (1+R/(δ/2)) * e
  rw [add_mul, one_mul]
  by_cases hs : e < δ/2
  · choose f hf using rate_nearest hδ hR hη hη'
    have hmono : StrictMono f := by
      intro i j hij
      by_contra! hji
      have hle : η'.2 (f j) ≤ η'.2 (f i) := by
        rcases hji.eq_or_lt with heq | hlt
        · exact (congrArg η'.2 heq).le
        · linarith only [hδ, hη'.gap _ _ hlt]
      have hi : |η.2 i - η'.2 (f i)| < δ/2 := (hf i).trans_lt hs
      have hj : |η.2 j - η'.2 (f j)| < δ/2 := (hf j).trans_lt hs
      linarith only [hη.gap i j hij, hle, (abs_lt.mp hi).1, (abs_lt.mp hj).2]
    rw [hmono.eq_id] at hf
    refine le_trans ((dist_pi_le_iff he).mpr ?_) (le_add_of_nonneg_right (by positivity))
    intro i
    rw [Real.dist_eq]
    exact hf i
  · have hlarge : R ≤ R / (δ/2) * e := by
      calc
        R = R / (δ/2) * (δ/2) := (div_mul_cancel₀ _ (by positivity)).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_of_not_gt hs) (by positivity)
    refine le_trans ((dist_pi_le_iff hR0.le).mpr ?_) (hlarge.trans (le_add_of_nonneg_left he))
    intro i
    rw [Real.dist_eq, abs_sub_le_iff]
    constructor <;> linarith only [hη.rate i, hη'.rate i, hη.rate_le i, hη'.rate_le i, hδ]

/-- Once rates coincide, interpolation on the common support isolates
the weight difference at any index. -/
private lemma weight_inverse (ℓ : ℕ) (hδ : 0 < δ) (hR : δ ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ η : Param ℓ, InBox δ R η → ∀ w : Fin ℓ → ℝ,
      dist η.1 w ≤ C * dist (first η) (first (w,η.2)) := by
  have hB := bound_pos ℓ (hδ.le.trans hR)
  refine ⟨bound ℓ R / (Real.exp (-R) * δ^(ℓ-1)), by positivity, ?_⟩
  intro η hη w
  apply (dist_pi_le_iff (by positivity)).mpr
  intro i
  have hs : (univ.erase i).card < 2*ℓ := by
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    have hi := i.isLt
    omega
  have h := probe_zero η (w,η.2) η.2 (hδ.le.trans hR) (rate_abs hδ hη) (univ.erase i) hs
  have hr : ∀ k, k ≠ i → ∃ j ∈ univ.erase i, η.2 j = η.2 k :=
    fun k hk => ⟨k, by simp [hk], rfl⟩
  rw [probe_single η η.2 _ i hr, probe_single (w,η.2) η.2 _ i hr] at h
  dsimp only at h
  rw [← sub_mul, ← sub_mul, mul_assoc, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)] at h
  rw [Real.dist_eq, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  exact le_trans (mul_le_mul_of_nonneg_left (mul_le_mul
    (Real.exp_le_exp.mpr (neg_le_neg (hη.rate_le i)))
    (product_lower hδ.le (fun _ hne => rate_sep hη hne.symm)) (by positivity)
    (Real.exp_pos _).le) (abs_nonneg _)) h

/-- Equation (33), lower bound. The inverse constant is uniform for the
enlarged parameter set. After recovering the locations, change just
the locations of the second mixture and compare its weights at fixed rates. -/
theorem first_inverse_lipschitz [NeZero ℓ] (hδ : 0 < δ) (hR : δ ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ η η' : Param ℓ, InBox δ R η → InBox δ R η' →
      dist η η' ≤ C * dist (first η) (first η') := by
  obtain ⟨L, hL, hfor⟩ := first_lipschitz (ℓ := ℓ) hδ hR
  obtain ⟨Y, hY, hy⟩ := rate_inverse ℓ hδ hR
  obtain ⟨W, hW, hw⟩ := weight_inverse ℓ hδ hR
  refine ⟨max (W*(1+L*Y)) Y, by positivity, ?_⟩
  intro η η' hη hη'
  let θ : Param ℓ := (η'.1,η.2)
  have hθ : InBox δ R θ :=
    ⟨hη'.weight, hη'.weight_le, hη'.total, hη.rate, hη.rate_le, hη.gap⟩
  have hy' := hy η η' hη hη'
  have hdist : dist η' θ = dist η.2 η'.2 := by
    rw [Prod.dist_eq]
    simp only [θ, dist_self, max_eq_right dist_nonneg, dist_comm η'.2 η.2]
  have hmass : dist (first η) (first θ) ≤ (1+L*Y) * dist (first η) (first η') := by
    have hf := hfor η' θ hη' hθ
    rw [hdist] at hf
    rw [add_mul, one_mul, mul_assoc]
    exact (dist_triangle _ (first η') _).trans
      (add_le_add le_rfl (hf.trans (mul_le_mul_of_nonneg_left hy' hL.le)))
  rw [Prod.dist_eq, max_mul_of_nonneg _ _ dist_nonneg, mul_assoc]
  exact max_le_max ((hw η hη η'.1).trans (mul_le_mul_of_nonneg_left hmass hW.le)) hy'

end GraphClustering.Degree
end
