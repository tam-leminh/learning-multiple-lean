module
public import Degree
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Order.Floor.Semiring

/-! Appendix N, Lean Lemma 17(i). The estimator uses the first 2ℓ empirical
degree frequencies. One admissible representative of each occupied cell
suffices. The admissible set can impose distinct bounds on each weight,
rate and gap inside the common box. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section

namespace GraphClustering.Degree

variable {ℓ n K : ℕ} {δ R : ℝ}

private def digit (hn : 0 < n) (x : ℝ) (hx : 0 ≤ x) (hxK : x < (K : ℝ)) :
    Fin (K * n) :=
  ⟨⌊x * n⌋₊, (Nat.floor_lt (by positivity : 0 ≤ x * n)).mpr (by
    rw [Nat.cast_mul]
    exact mul_lt_mul_of_pos_right hxK (by positivity))⟩

private theorem digit_close {x y : ℝ} (hn : 0 < n) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxK : x < (K : ℝ)) (hyK : y < (K : ℝ))
    (he : digit hn x hx hxK = digit hn y hy hyK) :
    |x - y| ≤ 1 / (n : ℝ) := by
  have h : ⌊x * n⌋₊ = ⌊y * n⌋₊ := congrArg Fin.val he
  have lx := Nat.floor_le (by positivity : 0 ≤ x * n)
  have ly := Nat.floor_le (by positivity : 0 ≤ y * n)
  have ux := Nat.lt_floor_add_one (x * n)
  have uy := Nat.lt_floor_add_one (y * n)
  rw [h] at lx ux
  rw [le_div_iff₀ (by positivity : 0 < (n : ℝ)), ← abs_of_nonneg
    (show 0 ≤ (n : ℝ) by positivity), ← abs_mul, abs_le]
  constructor <;> linarith only [lx, ly, ux, uy]

/-- The omitted coordinate of two probability vectors differs by at most
the sum of the coordinatewise error bounds on the remaining entries. -/
private theorem simplex_close [NeZero ℓ] {x y : Fin ℓ → ℝ} (j : Fin ℓ)
    (hx : ∑ i, x i = 1) (hy : ∑ i, y i = 1)
    (h : ∀ i, i ≠ j → |x i - y i| ≤ 1 / (n : ℝ)) :
    dist x y ≤ (ℓ : ℝ) / n := by
  apply (dist_pi_le_iff (by positivity)).mpr
  intro i
  rw [Real.dist_eq]
  by_cases he : i = j
  · subst i
    let s := (Finset.univ : Finset (Fin ℓ)).erase j
    have hz : x j - y j + ∑ i ∈ s, (x i - y i) = 0 := by
      unfold s
      rw [Finset.add_sum_erase _ (fun i => x i - y i) (Finset.mem_univ j),
        Finset.sum_sub_distrib, hx, hy, sub_self]
    have hc : s.card ≤ ℓ := by simpa using s.card_le_univ
    rw [eq_neg_of_add_eq_zero_left hz, abs_neg]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (s.sum_le_card_nsmul _ (1 / (n : ℝ))
      (fun i hi => h i (Finset.mem_erase.mp hi).1)).trans ?_
    rw [nsmul_eq_mul, ← mul_div_assoc, mul_one]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity)
  · exact (h i he).trans (div_le_div_of_nonneg_right
      (by exact_mod_cast (NeZero.one_le : 1 ≤ ℓ)) (by positivity))

private abbrev Code (ℓ m : ℕ) (j : Fin ℓ) :=
  ({i : Fin ℓ // i ≠ j} → Fin m) × (Fin ℓ → Fin m)

private theorem code_card [NeZero ℓ] (j : Fin ℓ) (m : ℕ) :
    Fintype.card (Code ℓ m j) = m ^ (2 * ℓ - 1) := by
  have hc : Fintype.card {i : Fin ℓ // i ≠ j} = ℓ - 1 := by
    convert Fintype.card_subtype_compl (fun i : Fin ℓ => i = j) using 1
    rw [Fintype.card_fin, Fintype.card_subtype_eq]
  unfold Code
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, hc, ← pow_add]
  congr 1
  omega

private theorem grid [NeZero ℓ] {S : Set (Param ℓ)} (hδ : 0 < δ)
    (hsub : ∀ η ∈ S, InBox δ R η)
    (hK : 1 < (K : ℝ)) (hRK : R < (K : ℝ)) (hn : 0 < n) :
    ∃ T : Finset (Param ℓ), T.card ≤ (K * n) ^ (2 * ℓ - 1) ∧
      (∀ η ∈ T, η ∈ S) ∧ ∀ η ∈ S, ∃ θ ∈ T, dist θ η ≤ (ℓ : ℝ) / n := by
  classical
  let j : Fin ℓ := ⟨ℓ - 1, Nat.sub_lt (NeZero.pos ℓ) Nat.one_pos⟩
  have box (η : S) : InBox δ R η.val := hsub η.val η.property
  let code : S → Code ℓ (K * n) j := fun η =>
    (fun i => digit hn (η.val.1 i) (hδ.le.trans ((box η).weight i))
        (lt_of_le_of_lt ((box η).weight_le i) hK),
     fun i => digit hn (η.val.2 i) (hδ.le.trans ((box η).rate i))
        (lt_of_le_of_lt ((box η).rate_le i) hRK))
  let rep : Set.range code → S := fun t => t.property.choose
  let val : Set.range code → Param ℓ := fun t => (rep t).val
  refine ⟨Finset.univ.image val, ?_, ?_, ?_⟩
  · refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ, ← code_card j]
    exact Fintype.card_subtype_le _
  · intro η hη
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hη
    exact (rep t).property
  · intro η hη
    let t := Set.rangeFactorization code ⟨η, hη⟩
    have ht : code (rep t) = code ⟨η, hη⟩ := t.property.choose_spec
    have hrep := box (rep t)
    have hη' := hsub η hη
    refine ⟨val t, Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩, ?_⟩
    rw [Prod.dist_eq, max_le_iff]
    constructor
    · refine simplex_close j hrep.total hη'.total ?_
      intro i hi
      exact digit_close hn (hδ.le.trans (hrep.weight i))
        (hδ.le.trans (hη'.weight i)) (lt_of_le_of_lt (hrep.weight_le i) hK)
        (lt_of_le_of_lt (hη'.weight_le i) hK) (congrFun (congrArg Prod.fst ht) ⟨i, hi⟩)
    · apply (dist_pi_le_iff (by positivity)).mpr
      intro i
      rw [Real.dist_eq]
      refine (digit_close hn (hδ.le.trans (hrep.rate i))
        (hδ.le.trans (hη'.rate i)) (lt_of_le_of_lt (hrep.rate_le i) hRK)
        (lt_of_le_of_lt (hη'.rate_le i) hRK) (congrFun (congrArg Prod.snd ht) i)).trans ?_
      exact div_le_div_of_nonneg_right (by exact_mod_cast (NeZero.one_le : 1 ≤ ℓ)) (by positivity)

/-- Finite minimization with a fixed tie rule. The proof retains measurability
of both the winner and its loss at each insertion. -/
private theorem best (S : Finset (Param ℓ)) (hne : S.Nonempty) :
    ∃ g : (Fin (2 * ℓ) → ℝ) → Param ℓ,
      Measurable g ∧ Measurable (fun z => dist (first (g z)) z) ∧
      (∀ z, g z ∈ S) ∧ ∀ z θ, θ ∈ S → dist (first (g z)) z ≤ dist (first θ) z := by
  classical
  induction S using Finset.induction_on with
  | empty => simp at hne
  | @insert a S _ ih =>
    have ha : Measurable (fun z => dist (first a) z) := measurable_const.dist measurable_id
    by_cases h : S.Nonempty
    · obtain ⟨g, hg, hm, hgS, hmin⟩ := ih h
      let p := fun z => dist (first a) z ≤ dist (first (g z)) z
      let f := fun z => if p z then a else g z
      have hp : MeasurableSet {z | p z} := measurableSet_le ha hm
      have hl (z) : dist (first (f z)) z =
          min (dist (first a) z) (dist (first (g z)) z) := by
        unfold f p
        split
        · exact (min_eq_left ‹_›).symm
        · exact (min_eq_right (le_of_not_ge ‹_›)).symm
      refine ⟨f, Measurable.ite hp measurable_const hg, ?_, ?_, ?_⟩
      · simp only [hl]
        exact ha.min hm
      · intro z
        unfold f
        split
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (hgS z)
      · intro z θ hθ
        rw [hl]
        rcases Finset.mem_insert.mp hθ with rfl | hθ
        · exact min_le_left _ _
        · exact le_trans (min_le_right _ _) (hmin z θ hθ)
    · rw [Finset.not_nonempty_iff_eq_empty.mp h]
      exact ⟨fun _ => a, measurable_const, ha, by simp, by simp⟩

/-- Lemma 17(i), Step 3. Given (33), a measurable function of the first
2ℓ degree frequencies takes at most A n^(2ℓ−1) values in the prescribed
admissible set S and is uniformly stable in their maximum error. -/
theorem exists_degree_fit [NeZero ℓ] {c C : ℝ} {S : Set (Param ℓ)}
    (hδ : 0 < δ) (hR : δ ≤ R) (hbox : S.Nonempty)
    (hsub : ∀ η ∈ S, InBox δ R η) (hc : 0 ≤ c) (hC : 0 ≤ C)
    (hinv : ∀ η θ : Param ℓ, InBox δ R η → InBox δ R θ →
      dist η θ ≤ c * dist (first η) (first θ))
    (hfwd : ∀ η θ : Param ℓ, InBox δ R η → InBox δ R θ →
      dist (first η) (first θ) ≤ C * dist η θ) :
    ∃ (A : ℕ) (B : ℝ), 0 < B ∧ ∀ n : ℕ, 0 < n →
      ∃ (g : (Fin (2 * ℓ) → ℝ) → Param ℓ) (T : Finset (Param ℓ)),
        Measurable g ∧ T.card ≤ A * n ^ (2 * ℓ - 1) ∧
        (∀ η ∈ T, η ∈ S) ∧ (∀ z, g z ∈ T) ∧
        ∀ z η, η ∈ S → dist (g z) η ≤ B * (1 / (n : ℝ) + dist z (first η)) := by
  let K := ⌈R + 1⌉₊ + 1
  have hK : 1 < (K : ℝ) := by
    unfold K
    push_cast
    linarith [Nat.le_ceil (R + 1)]
  have hRK : R < (K : ℝ) := by
    unfold K
    push_cast
    linarith [Nat.le_ceil (R + 1)]
  let B : ℝ := c * (C * ℓ + 2) + 1
  refine ⟨K ^ (2 * ℓ - 1), B, by unfold B; positivity, ?_⟩
  intro n hn
  obtain ⟨T, hcard, hT, hcover⟩ := grid hδ hsub hK hRK hn
  obtain ⟨η₀, hη₀⟩ := hbox
  obtain ⟨θ₀, hθ₀, _⟩ := hcover η₀ hη₀
  obtain ⟨g, hg, _, hgT, hmin⟩ := best T ⟨θ₀, hθ₀⟩
  rw [mul_pow] at hcard
  refine ⟨g, T, hg, hcard, hT, hgT, ?_⟩
  intro z η hη
  obtain ⟨θ, hθ, hd⟩ := hcover η hη
  have hfit : dist (first (g z)) (first η) ≤ C * (ℓ / (n : ℝ)) + 2 * dist z (first η) := by
    have hd' := (hfwd θ η (hsub θ (hT θ hθ)) (hsub η hη)).trans
      (mul_le_mul_of_nonneg_left hd hC)
    linarith only [hd', hmin z θ hθ, dist_triangle (first (g z)) z (first η),
      dist_triangle (first θ) (first η) z, dist_comm (first η) z]
  refine (hinv (g z) η (hsub _ (hT _ (hgT z))) (hsub η hη)).trans
    ((mul_le_mul_of_nonneg_left hfit hc).trans ?_)
  rw [show (ℓ : ℝ) / n = ℓ * (1 / (n : ℝ)) by ring]
  have h1 : c * (C * ℓ) ≤ B := by unfold B; linarith
  have h2 : c * 2 ≤ B := by unfold B; linarith [show 0 ≤ c * C * ℓ by positivity]
  linarith only [mul_le_mul_of_nonneg_right h1 (show 0 ≤ 1 / (n : ℝ) by positivity),
    mul_le_mul_of_nonneg_right h2 (dist_nonneg (x := z) (y := first η))]

end GraphClustering.Degree
end
