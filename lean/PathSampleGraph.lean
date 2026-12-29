module

public import DegreeLaw

/-! Appendix N, Step 4 of Lean Lemma 18. Independent finite tables replace
the edge uniforms at each vertex. Once the labels have been drawn, each
edge reads exactly one entry in the block of its first vertex. -/

@[expose] public section
noncomputable section

namespace GraphClustering.Path

open Degree Finset

abbrev EdgeTable (n ℓ : ℕ) := (Fin n × Label ℓ × Label ℓ) → Bool

variable {ℓ n : ℕ} {δ R τ : ℝ} {η : Param ℓ}

/-- Edge bits are sampled for all possible ordered pairs of labels. The
diagonal and lower triangle have zero rate, as in the graph model. -/
def tableRate (η : Param ℓ) (τ : ℝ) (i : Fin n) (a : Fin n × Label ℓ × Label ℓ) : ℝ :=
  edgeRate η τ (fun j => if j = i then a.2.1 else a.2.2) (i, a.1)

def tableMass (η : Param ℓ) (τ : ℝ) (i : Fin n) (T : EdgeTable n ℓ) : ℝ :=
  ∏ a, coin (tableRate η τ i a) (T a)

def tableGraph (x : Fin n → Label ℓ) (T : Fin n → EdgeTable n ℓ) : Graph n :=
  fun e => T e.1 (e.2, x e.1, x e.2)

theorem tableMass_total (η : Param ℓ) (τ : ℝ) (i : Fin n) :
    ∑ T, tableMass η τ i T = 1 :=
  product_total (w := fun a => coin (tableRate η τ i a)) fun _ => coin_total _

theorem tableMass_nonneg (hδ : 0 < δ) (hη : InBox δ R η) (ht : |τ| ≤ 1)
    (hn : 2 * R ^ 2 / δ ≤ (n : ℝ)) (i : Fin n) (T : EdgeTable n ℓ) :
    0 ≤ tableMass η τ i T := by
  refine prod_nonneg fun a _ => ?_
  have h := rate_bounds hδ hη ht (fun j => if j = i then a.2.1 else a.2.2) (i, a.1)
  unfold coin
  split
  · exact h.1
  · exact sub_nonneg.mpr (h.2.trans (div_le_one_of_le₀ hn (by positivity)))

theorem tableRate_selected (η : Param ℓ) (τ : ℝ) (x : Fin n → Label ℓ) (i j : Fin n) :
    tableRate η τ i (j, x i, x j) = edgeRate η τ x (i,j) := by
  by_cases h : j = i
  · subst j
    simp [tableRate, edgeRate]
  · simp [tableRate, edgeRate, h]

/-- The induced subgraph away from vertex i uses none of block i. -/
theorem tableGraph_away {x y : Fin n → Label ℓ} {T U : Fin n → EdgeTable n ℓ}
    (i : Fin n) (hx : ∀ j, j ≠ i → x j = y j) (hT : ∀ j, j ≠ i → T j = U j)
    (e : Edge n) (h₁ : e.1 ≠ i) (h₂ : e.2 ≠ i) :
    tableGraph x T e = tableGraph y U e := by
  rw [tableGraph, tableGraph, hT _ h₁, hx _ h₁, hx _ h₂]

private def gate (x : Fin n → Label ℓ) (g : Graph n) (i : Fin n)
    (a : Fin n × Label ℓ × Label ℓ) (b : Bool) : ℝ :=
  if a.2 = (x i, x a.1) then (if b = g (i, a.1) then 1 else 0) else 1

private theorem gate_selected (x : Fin n → Label ℓ) (g : Graph n)
    (i : Fin n) (T : EdgeTable n ℓ) :
    (∏ a, gate x g i a (T a)) = if ∀ j, T (j, x i, x j) = g (i,j) then 1 else 0 := by
  rw [Fintype.prod_prod_type]
  have hh (j : Fin n) : (∏ u, gate x g i (j,u) (T (j,u))) =
      if T (j, x i, x j) = g (i,j) then (1 : ℝ) else 0 := by
    simp [gate]
  simp only [hh]
  by_cases h : ∀ j, T (j, x i, x j) = g (i,j)
  · simp [h]
  rw [ite_eq_right h]
  push Not at h
  obtain ⟨j,hj⟩ := h
  exact prod_eq_zero (mem_univ j) (ite_eq_right hj)

/-- At a fixed vertex, summing over all entries not selected by the labels
leaves the product of the desired edge probabilities in that row. -/
theorem tableMass_row (η : Param ℓ) (τ : ℝ) (i : Fin n) (x : Fin n → Label ℓ)
    (g : Graph n) :
    (∑ T : EdgeTable n ℓ, if ∀ j, T (j, x i, x j) = g (i,j) then tableMass η τ i T else 0) =
      ∏ j, coin (edgeRate η τ x (i,j)) (g (i,j)) := by
  let w (a : Fin n × Label ℓ × Label ℓ) (b : Bool) :=
    coin (tableRate η τ i a) b * gate x g i a b
  have hw (a : Fin n × Label ℓ × Label ℓ) : (∑ b, w a b) =
      if a.2 = (x i, x a.1) then coin (tableRate η τ i a) (g (i, a.1)) else 1 := by
    by_cases h : a.2 = (x i, x a.1)
    · simp [w, gate, h, mul_ite]
    · simp only [w, gate, ite_eq_right h, mul_one, coin_total]
  calc
    _ = ∑ T : EdgeTable n ℓ, ∏ a, w a (T a) := by
      refine sum_congr rfl fun T _ => ?_
      simp only [w, prod_mul_distrib, gate_selected, mul_ite, mul_one, mul_zero, tableMass]
    _ = ∏ a, ∑ b, w a b := (Fintype.prod_sum (κ := fun _ => Bool) w).symm
    _ = _ := by
      simp only [hw]
      rw [Fintype.prod_prod_type]
      refine prod_congr rfl fun j _ => ?_
      simp [tableRate_selected]

end GraphClustering.Path
end
