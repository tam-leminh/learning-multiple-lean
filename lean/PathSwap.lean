module

public import PathSwapDefs
public import DegreeLaw
public import DegreeMass

/-!
Appendix N, Lean Lemma 18, Step 1. The exact likelihood ratio before the
logarithmic approximation in (39). Each observed edge contributes the
two endpoint rates, which are absorbed by the Poisson posterior factors.
The sign factor is unchanged by the exchange.
-/

@[expose] public section
noncomputable section

namespace GraphClustering.Path
open Degree Finset

variable {ℓ n : ℕ}

/-- Each present edge supplies one copy of the rate at each endpoint. -/
theorem edge_product_degrees (Y : Fin n → ℝ) (g : Graph n)
    (hg : ∀ e, g e = true → e.1 < e.2) :
    (∏ e : Edge n, if g e then Y e.1 * Y e.2 else 1) =
      ∏ i, Y i ^ degree g i := by
  simp only [degree, ← prod_pow_eq_pow_sum]
  rw [prod_comm]
  apply prod_congr rfl
  intro e _
  cases h : g e with
  | false => simp
  | true =>
    have hne := (hg e h).ne
    have hlocal (i : Fin n) :
        (if e.1 = i ∨ e.2 = i then Y i else 1) =
          (if e.1 = i then Y i else 1) * (if e.2 = i then Y i else 1) := by
      by_cases he : e.1 = i
      · subst i
        simp [hne.symm]
      · by_cases hf : e.2 = i <;> simp [he, hf]
    simp
    simp only [hlocal, prod_mul_distrib]
    simp

private def signProduct (η : Param ℓ) (τ : ℝ) (x : Fin n → Label ℓ) (g : Graph n) : ℝ :=
  ∏ e : Edge n, if g e then
    (if (x e.1).2 = (x e.2).2 then 1 + τ else 1 - τ) / (mean η * n)
    else 1

private def absentProduct (η : Param ℓ) (τ : ℝ) (x : Fin n → Label ℓ) (g : Graph n) : ℝ :=
  ∏ e : Edge n, if g e then 1 else 1 - edgeRate η τ x e

private theorem edge_product_split (η : Param ℓ) (τ : ℝ) (x : Fin n → Label ℓ) (g : Graph n)
    (hg : ∀ e, g e = true → e.1 < e.2) :
    (∏ e, coin (edgeRate η τ x e) (g e)) =
      (∏ i, η.2 (x i).1 ^ degree g i) * signProduct η τ x g * absentProduct η τ x g := by
  unfold signProduct absentProduct
  rw [← edge_product_degrees (fun i => η.2 (x i).1) g hg,
    ← prod_mul_distrib, ← prod_mul_distrib]
  apply prod_congr rfl
  intro e _
  cases he : g e with
  | false => simp [coin]
  | true =>
    simp only [coin, edgeRate, hg e he, ite_true, mul_one]
    exact mul_div_assoc _ _ _

private theorem posterior_exp (η : Param ℓ) (k : ℕ) (j : Fin ℓ) :
    posterior η k j * Real.exp (η.2 j) =
      η.1 j * η.2 j ^ k / k.factorial / mass η k := by
  unfold posterior phi
  rw [div_mul_eq_mul_div, ← mul_div_assoc, div_mul_eq_mul_div]
  congr 2
  rw [mul_assoc, mul_right_comm (Real.exp _), ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

private theorem vertex_exchange (η : Param ℓ) (k : ℕ) (u : Label ℓ) (j : Fin ℓ) :
    labelWeight η u * η.2 u.1 ^ k * posterior η k j * Real.exp (η.2 j) =
      labelWeight η (j, u.2) * η.2 j ^ k * posterior η k u.1 * Real.exp (η.2 u.1) := by
  rw [mul_assoc, posterior_exp, mul_assoc _ (posterior _ _ _), posterior_exp]
  simp only [labelWeight]
  ring

/-- The cross-product identity holds for every Boolean array. A set entry
on or below the diagonal makes both joint masses zero. -/
theorem jointMass_cross (η : Param ℓ) (τ : ℝ) (x : Fin n → Label ℓ) (g : Graph n)
    (h : Fin n → Fin ℓ) :
    jointMass η τ x g h * swapFactor η τ (swapLabels x h) g =
      swappedMass η τ x g h * swapFactor η τ x g := by
  by_cases hg : ∀ e, g e = true → e.1 < e.2
  · have hv := prod_congr (s₁ := univ) rfl
      (fun i _ => vertex_exchange η (degree g i) (x i) (h i))
    simp only [prod_mul_distrib, ← Real.exp_sum] at hv
    have hs : signProduct η τ (swapLabels x h) g = signProduct η τ x g := rfl
    rw [swappedMass, jointMass, jointMass, edge_product_split η τ x g hg,
      edge_product_split η τ (swapLabels x h) g hg, hs]
    change _ * (Real.exp (∑ i, η.2 (h i)) * absentProduct η τ (swapLabels x h) g) =
      _ * (Real.exp (∑ i, η.2 (x i).1) * absentProduct η τ x g)
    have hw := congrArg (fun a => a * signProduct η τ x g * absentProduct η τ x g *
      absentProduct η τ (swapLabels x h) g) hv
    simp only [swapLabels] at hw ⊢
    linarith only [hw]
  · push Not at hg
    obtain ⟨e, he, he'⟩ := hg
    have hz (y : Fin n → Label ℓ) : (∏ a, coin (edgeRate η τ y a) (g a)) = 0 :=
      prod_eq_zero (mem_univ e) (by simp [coin, edgeRate, he, he'])
    simp only [swappedMass, jointMass, hz, mul_zero, zero_mul]

/-- The ratio in Step 1 only divides by the absent-edge correction. It
therefore also holds at atoms of zero mass. -/
theorem jointMass_eq_swappedMass (η : Param ℓ) (τ : ℝ) (x : Fin n → Label ℓ) (g : Graph n)
    (h : Fin n → Fin ℓ) (he : ∀ e, edgeRate η τ (swapLabels x h) e < 1) :
    jointMass η τ x g h =
      swappedMass η τ x g h * (swapFactor η τ x g / swapFactor η τ (swapLabels x h) g) := by
  rw [← mul_div_assoc, eq_div_iff (swapFactor_pos η τ (swapLabels x h) g he).ne']
  exact jointMass_cross η τ x g h

variable {η : Param ℓ} {δ R τ : ℝ}

/-- The fixed box assumptions give the exact ratio for all sufficiently
large n. Both signs and the auxiliary type draws remain in the atom. -/
theorem jointMass_swap (hδ : 0 < δ) (hη : InBox δ R η) (ht : |τ| ≤ 1)
    (hn : 2 * R ^ 2 / δ < n) (x : Fin n → Label ℓ) (g : Graph n) (h : Fin n → Fin ℓ) :
    jointMass η τ x g h =
      swappedMass η τ x g h * (swapFactor η τ x g / swapFactor η τ (swapLabels x h) g) := by
  have hn' : 0 < (n : ℝ) := lt_of_le_of_lt (by positivity) hn
  apply jointMass_eq_swappedMass
  exact fun e => (rate_bounds hδ hη ht _ e).2.trans_lt ((div_lt_one hn').mpr hn)

variable [NeZero ℓ]

/-- The joint mass is nonnegative under the finite graph assumptions.
The same result for the comparison law follows by exchanging the types. -/
theorem jointMass_nonneg (hδ : 0 < δ) (hη : InBox δ R η) (ht : |τ| ≤ 1)
    (hn : 2 * R ^ 2 / δ ≤ n) (x : Fin n → Label ℓ) (g : Graph n) (h : Fin n → Fin ℓ) :
    0 ≤ jointMass η τ x g h := by
  have hp (i : Fin n) : 0 ≤ labelWeight η (x i) :=
    div_nonneg (hδ.le.trans (hη.weight _)) (by norm_num)
  refine mul_nonneg (mul_nonneg (prod_nonneg fun i _ => hp i) (prod_nonneg ?_))
    (prod_nonneg fun i _ => (posterior_pos hδ hη _ _).le)
  intro e _
  have hr := rate_bounds hδ hη ht x e
  unfold coin
  split
  · exact hr.1
  · exact sub_nonneg.mpr (hr.2.trans (div_le_one_of_le₀ hn (by positivity)))

/-- Summing out the posterior draws recovers the original joint law of the
labels and graph. -/
theorem jointMass_marginal (hδ : 0 < δ) (hη : InBox δ R η)
    (τ : ℝ) (x : Fin n → Label ℓ) (g : Graph n) :
    ∑ h, jointMass η τ x g h =
      (∏ i, labelWeight η (x i)) * ∏ e, coin (edgeRate η τ x e) (g e) := by
  unfold jointMass
  rw [← mul_sum, product_total (w := fun i => posterior η (degree g i))
    (fun i => posterior_sum hδ hη _), mul_one]

theorem jointMass_total (hδ : 0 < δ) (hη : InBox δ R η) (τ : ℝ) :
    ∑ x, ∑ g : Graph n, ∑ h, jointMass η τ x g h = 1 := by
  simp only [jointMass_marginal hδ hη, ← mul_sum]
  simpa only [graphAvg, edgeAvg, mul_one] using graph_total (n := n) hη τ

omit [NeZero ℓ] in
/-- The two laws have the same graph marginal. This is an exact involution
on the vertex labels and auxiliary type vectors at every fixed graph. -/
theorem swappedMass_graph (η : Param ℓ) (τ : ℝ) (g : Graph n) :
    ∑ x, ∑ h, swappedMass η τ x g h = ∑ x, ∑ h, jointMass η τ x g h := by
  let e : Equiv.Perm ((Fin n → Label ℓ) × (Fin n → Fin ℓ)) :=
    { toFun := fun p => (swapLabels p.1 p.2, fun i => (p.1 i).1)
      invFun := fun p => (swapLabels p.1 p.2, fun i => (p.1 i).1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  exact Equiv.sum_comp e (fun p => jointMass η τ p.1 g p.2)

theorem swappedMass_total (hδ : 0 < δ) (hη : InBox δ R η) (τ : ℝ) :
    ∑ x, ∑ g : Graph n, ∑ h, swappedMass η τ x g h = 1 := by
  rw [sum_comm]
  simp only [swappedMass_graph]
  rw [sum_comm]
  exact jointMass_total hδ hη τ

end GraphClustering.Path
end
