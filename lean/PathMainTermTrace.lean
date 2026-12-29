module

public import PathMainTermError

/-! Extra Bernoulli variance factors for the trace main term in (45).
The estimate allows any endpoint correction obeying the pointwise bound
and arbitrary path edge probabilities bounded by K/n. -/

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
open Finset GraphClustering.Degree
namespace GraphClustering.Path

variable {ℓ n j L : ℕ} {η : Param ℓ} {δ R H B C K : ℝ} {e f : Candidate}

theorem endpointPoisson_bound (hδ : 0 < δ) (hη : InBox δ R η)
    (he : MainControlled η H B e) (hf : MainControlled η H B f) (i : Fin ℓ) :
    |endpointPoisson η e f i| ≤ H^2 := by
  have hh := (phi_hasSum (η.2 i)).mul_right (H ^ 2)
  rw [one_mul] at hh
  rw [endpointPoisson, ← Real.norm_eq_abs]
  refine tsum_of_norm_bounded hh fun k => ?_
  have hp := (phi_pos (hδ.trans_le (hη.rate i)) k).le
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp, abs_mul, sq]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (he.h_le _) (hf.h_le _) (abs_nonneg _)
    ((abs_nonneg _).trans (he.h_le (k+1)))) hp

theorem poissonFactor_bound (hδ : 0 < δ) (hη : InBox δ R η)
    (he : MainControlled η H B e) (hf : MainControlled η H B f)
    (x : Fin (j+2) → Fin ℓ) : |poissonFactor η e f j x| ≤ H^4 := by
  rw [poissonFactor, abs_mul, show H^4 = H^2 * H^2 by ring]
  exact mul_le_mul (endpointPoisson_bound hδ hη he hf _) (endpointPoisson_bound hδ hη he hf _)
    (abs_nonneg _) (sq_nonneg _)

private theorem product_correction {α : Type*} [DecidableEq α] (s : Finset α) (p : α → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ K / n) (hK : K ≤ n) (hn : 0 < n) :
    |(∏ i ∈ s, (1 - p i)) - 1| ≤ (s.card:ℝ) * (K / n) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hu := (hp i).2.trans ((div_le_one (by positivity : 0 < (n:ℝ))).mpr hK)
    have ha : |1 - p i| ≤ 1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr hu)]
      exact sub_le_self _ (hp i).1
    rw [prod_insert hi, card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      show (1 - p i) * (∏ t ∈ s, (1 - p t)) - 1 =
        (1 - p i) * ((∏ t ∈ s, (1 - p t)) - 1) + (-p i) by ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) ha).trans ih
    · rw [abs_neg, abs_of_nonneg (hp i).1]
      exact (hp i).2

theorem trace_factor_error (hδ : 0 < δ) (hη : InBox δ R η)
    (he : MainControlled η H B e) (hf : MainControlled η H B f)
    (hn : 0 < n) (hK₀ : 0 ≤ K) (hK : K ≤ n)
    (x : Fin (j+2) → Fin ℓ) {F : ℝ}
    (hF : |F - poissonFactor η e f j x| ≤ C * ((j:ℝ)+2) / n)
    (p : Fin (j+1) → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ K / n) :
    |F * (∏ i, (1 - p i)) - poissonFactor η e f j x| ≤
      (C + H^4*K) * ((j:ℝ)+2) / n := by
  let P := ∏ i, (1 - p i)
  let A := poissonFactor η e f j x
  have hP : |P| ≤ 1 := by
    unfold P
    rw [abs_prod]
    refine prod_le_one₀ (fun i _ => abs_nonneg _) fun i _ => ?_
    have hu := (hp i).2.trans ((div_le_one (by positivity : 0 < (n:ℝ))).mpr hK)
    rw [abs_of_nonneg (sub_nonneg.mpr hu)]
    exact sub_le_self _ (hp i).1
  have hQ : |P - 1| ≤ ((j:ℝ)+2) * (K / n) := by
    refine (product_correction univ p hp hK hn).trans ?_
    rw [card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  change |F * P - A| ≤ _
  rw [show F * P - A = (F - A) * P + A * (P-1) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h₁ := (mul_le_of_le_one_right (abs_nonneg _) hP).trans hF
  have h₂ := mul_le_mul (poissonFactor_bound hδ hη he hf x) hQ (abs_nonneg _) (by positivity)
  exact (add_le_add h₁ h₂).trans_eq (by ring)

end GraphClustering.Path
end

