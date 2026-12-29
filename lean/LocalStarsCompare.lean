module

public import LocalBase

/-! Comparing the independent exterior stars to an array of independent
Bernoulli entries. The first-order coefficient of a star probability is
linear in the rates, so mixing the rates changes it by o(1/n). -/

@[expose] public section
noncomputable section

open Finset Filter Topology GraphClustering.Degree

namespace GraphClustering.LocalLaw

variable {ℓ : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    {η : Param ℓ} {δ R τ : ℝ}

private theorem product_l1 {A : Type} [Fintype A] {p q : A → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hp1 : ∑ i, p i = 1) (hq1 : ∑ i, q i = 1) (N : ℕ) :
    ∑ u : Fin N → A, |(∏ j, p (u j)) - ∏ j, q (u j)| ≤
      N * ∑ i, |p i - q i| := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (N + 1) => A)).sum_comp,
      Fintype.sum_prod_type]
    simp only [Fin.prod_univ_succ, Fin.consEquiv, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ]
    calc
      _ ≤ ∑ i, ∑ u : Fin N → A, (p i * |(∏ j, p (u j)) - ∏ j, q (u j)| +
          |p i - q i| * ∏ j, q (u j)) := by
        refine sum_le_sum fun i _ => sum_le_sum fun u _ => ?_
        have he (a b : ℝ) : p i * a - q i * b = p i * (a - b) + (p i - q i) * b := by ring
        rw [he]
        refine (abs_add_le _ _).trans_eq ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (hp i),
          abs_of_nonneg (prod_nonneg fun j _ => hq (u j))]
      _ ≤ _ := by
        have hqt := product_total (w := fun _ : Fin N => q) (fun _ => hq1)
        simp only [sum_add_distrib, ← mul_sum, hqt, mul_one]
        rw [← sum_mul, hp1, one_mul, Nat.cast_succ, add_mul, one_mul]
        exact add_le_add ih le_rfl

omit [Fintype V] in
private theorem star_first_order (s : Finset V) (u : V → Bool) :
    ∃ D : (V → ℝ) →ₗ[ℝ] ℝ, ∀ r : V → ℝ,
      Tendsto (fun n : ℕ => (n : ℝ) *
        ((∏ i ∈ s, coin (r i / n) (u i)) - ∏ i ∈ s, coin 0 (u i))) atTop (𝓝 (D r)) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, fun r => ?_⟩
    simp
  | @insert i s hi ih =>
    obtain ⟨D,hD⟩ := ih
    let B := ∏ j ∈ s, coin 0 (u j)
    let m : ℝ := if u i then 1 else -1
    refine ⟨coin 0 (u i) • D + (m * B) • LinearMap.proj i, fun r => ?_⟩
    have ht : Tendsto (fun n : ℕ => coin (r i / n) (u i)) atTop (𝓝 (coin 0 (u i))) := by
      have h := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop (r i)
      cases h' : u i <;> simp only [coin, Bool.false_eq_true, ite_false, ite_true]
      · exact tendsto_const_nhds.sub h
      · exact h
    change Tendsto _ _ (𝓝 (coin 0 (u i) * D r + (m * B) * r i))
    refine ((ht.mul (hD r)).add_const ((m * B) * r i)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have he : (n : ℝ) * (coin (r i / n) (u i) - coin 0 (u i)) = m * r i := by
      cases h' : u i <;> simp [m, coin, h'] <;> field_simp
    rw [prod_insert hi, prod_insert hi]
    change _ + (m * B) * r i = (n : ℝ) * (_ - coin 0 (u i) * B)
    unfold B at *
    linarith only [congrArg (fun z => z * ∏ j ∈ s, coin 0 (u j)) he]

def independentStar (n : ℕ) (y : V → ℝ) (u : V → Bool) : ℝ :=
  ∏ i, coin (y i / n) (u i)

variable [NeZero ℓ]

private theorem rate_mean (hδ : 0 < δ) (hη : InBox δ R η)
    (τ : ℝ) (b : Label ℓ) :
    ∑ a, labelWeight η a * rate η τ b a = η.2 b.1 := by
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ j, (η.1 j * η.2 j) * (η.2 b.1 / mean η) := by
      apply sum_congr rfl
      intro j _
      cases h : b.2 <;> simp [labelWeight, rate, h] <;> ring
    _ = _ := by
      rw [← sum_mul]
      change mean η * _ = _
      rw [mul_div_cancel₀ _ (mean_pos hδ hη).ne']

private theorem atom_diff (hδ : 0 < δ) (hη : InBox δ R η)
    (τ : ℝ) (x : V → Label ℓ) (u : V → Bool) :
    Tendsto (fun n : ℕ => (n : ℝ) * |starMass n η τ x u -
      independentStar n (fun i => η.2 (x i).1) u|) atTop (𝓝 0) := by
  let r (a : Label ℓ) (i : V) := rate η τ (x i) a
  let y (i : V) := η.2 (x i).1
  obtain ⟨D,hD⟩ := star_first_order univ u
  have hsum : ∑ a, labelWeight η a • r a = y := by
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, r, y]
    exact rate_mean hδ hη τ (x i)
  have he : ∑ a, labelWeight η a * D (r a) = D y := by
    rw [← hsum, map_sum]
    simp only [map_smul, smul_eq_mul]
  have h₁ := tendsto_finsetSum univ fun a _ => (hD (r a)).const_mul (labelWeight η a)
  rw [he] at h₁
  have h₂ := (h₁.sub (hD y)).abs
  rw [sub_self, abs_zero] at h₂
  refine h₂.congr' ?_
  filter_upwards with n
  unfold starMass independentStar
  simp only [r, y, mul_left_comm (labelWeight η _ : ℝ) (n : ℝ), ← mul_sum,
    mul_sub, sum_sub_distrib]
  rw [← sum_mul, label_total hη, one_mul]
  rw [sub_sub_sub_cancel_right, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n)]

omit [NeZero ℓ] in
private theorem independentStar_total (n : ℕ) (y : V → ℝ) :
    ∑ u, independentStar n y u = 1 :=
  product_total (w := fun i => coin (y i / n)) fun _ => coin_total _

omit [NeZero ℓ] in
private theorem star_total (hη : InBox δ R η) (n : ℕ) (τ : ℝ) (x : V → Label ℓ) :
    ∑ u, starMass n η τ x u = 1 := by
  unfold starMass
  rw [sum_comm]
  simp only [← mul_sum, product_total (w := fun i => coin (_ / n)) (fun _ => coin_total _),
    mul_one, label_total hη]

omit [NeZero ℓ] [DecidableEq V] in
private theorem independentStar_nonneg (n : ℕ) {y : V → ℝ} (hy : ∀ i, 0 ≤ y i)
    (hn : ∀ i, y i ≤ n) (u : V → Bool) :
    0 ≤ independentStar n y u := by
  apply prod_nonneg
  intro i _
  unfold coin
  split
  · exact div_nonneg (hy i) (Nat.cast_nonneg _)
  · exact sub_nonneg.mpr (div_le_one_of_le₀ (hn i) (Nat.cast_nonneg _))

private theorem rate_nonneg (hδ : 0 < δ) (hη : InBox δ R η) (ht : |τ| ≤ 1)
    (a b : Label ℓ) : 0 ≤ rate η τ a b := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp ht
  have hp : 0 ≤ (if a.2 = b.2 then 1+τ else 1-τ) := by split <;> linarith
  exact div_nonneg (mul_nonneg (mul_nonneg (hδ.le.trans (hη.rate _))
    (hδ.le.trans (hη.rate _))) hp) (mean_pos hδ hη).le

omit [DecidableEq V] in
private theorem star_nonneg (hδ : 0 < δ) (hη : InBox δ R η) (ht : |τ| ≤ 1)
    (x : V → Label ℓ) : ∀ᶠ n : ℕ in atTop, ∀ u, 0 ≤ starMass n η τ x u := by
  have hr : ∀ᶠ n : ℕ in atTop, ∀ a b, rate η τ a b ≤ n :=
    eventually_all.mpr fun a => eventually_all.mpr fun b =>
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop _)
  filter_upwards [hr] with n hn
  intro u
  refine sum_nonneg fun a _ => mul_nonneg
    (div_nonneg (hδ.le.trans (hη.weight _)) (by norm_num)) ?_
  exact independentStar_nonneg n (y := fun i => rate η τ (x i) a)
    (fun i => rate_nonneg hδ hη ht _ _) (fun i => hn _ _) u

/-- Probability of the same degree counts when all the individual
incidences are independent, with mean yᵢ/n for a vertex i. -/
def independentProb (n : ℕ) (y : V → ℝ) (d : V → ℕ) : ℝ :=
  ∑ u : Fin (n - Fintype.card V) → V → Bool, (∏ j, independentStar n y (u j)) *
    if ∀ i, (∑ j, if u j i then (1:ℕ) else 0) = d i then 1 else 0

/-- The total variation error from replacing the stars by completely
independent Bernoulli edges vanishes for every fixed finite core. -/
theorem starProb_comparison (hδ : 0 < δ) (hη : InBox δ R η) (ht : |τ| ≤ 1)
    (x : V → Label ℓ) (d : V → ℕ) :
    Tendsto (fun n => starProb n η τ x d - independentProb n (fun i => η.2 (x i).1) d)
      atTop (𝓝 0) := by
  let y := fun i => η.2 (x i).1
  have hv := tendsto_finsetSum univ fun u _ => atom_diff hδ hη τ x u
  simp only [sum_const_zero, ← mul_sum] at hv
  apply squeeze_zero_norm' _ hv
  filter_upwards [star_nonneg hδ hη ht x,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop R)] with n hp hn
  have hq := independentStar_nonneg n (y := y)
    (fun i => hδ.le.trans (hη.rate _)) (fun i => (hη.rate_le _).trans hn)
  rw [Real.norm_eq_abs, starProb, independentProb, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  refine le_trans ?_ ((product_l1 hp hq (star_total hη n τ x) (independentStar_total n y)
    (n - Fintype.card V)).trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.sub_le n (Fintype.card V))) (sum_nonneg fun _ _ => abs_nonneg _)))
  apply sum_le_sum
  intro u _
  rw [← sub_mul, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (by split <;> norm_num)

end GraphClustering.LocalLaw
end
