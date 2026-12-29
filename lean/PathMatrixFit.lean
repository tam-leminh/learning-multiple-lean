module

public import DegreeResult
public import PathMatrixRates
public import PathMatrixTransfer

/-! Appendix N, Step 6. Transfer of conditional failure probabilities
to the actual same-graph estimator of Lean Lemma 17. -/

@[expose] public section
open Finset Real Filter
namespace GraphClustering.Path
open Degree
noncomputable section

variable {ℓ n : ℕ} {η θ : Param ℓ} {δ R τ K : ℝ}

abbrev Outcome (n ℓ : ℕ) := (Fin n → Label ℓ) × Graph n

def weight (θ : Param ℓ) (τ : ℝ) (y : Outcome n ℓ) : ℝ :=
  (∏ i, labelWeight θ (y.1 i)) * ∏ e, coin (edgeRate θ τ y.1 e) (y.2 e)

theorem law_sum (θ : Param ℓ) (τ : ℝ) (F : (Fin n → Label ℓ) → Graph n → ℝ) :
    law θ τ F = ∑ y : Outcome n ℓ, weight θ τ y * F y.1 y.2 := by
  unfold Outcome
  rw [Fintype.sum_prod_type]
  simp only [law, edgeAvg, weight, mul_sum, mul_assoc]

theorem weight_nonneg (hδ : 0 < δ) (hθ : InBox δ R θ) (ht : |τ| ≤ 1)
    (hn : 4 * R ^ 2 / δ ≤ n) (y : Outcome n ℓ) : 0 ≤ weight θ τ y := by
  refine mul_nonneg (prod_nonneg fun _ _ =>
    div_nonneg (hδ.le.trans (hθ.weight _)) (by norm_num)) (prod_nonneg ?_)
  intro e _
  have h := Degree.rate_bounds hδ hθ ht y.1 e
  unfold coin
  split
  · exact h.1
  · apply sub_nonneg.mpr
    apply h.2.trans
    apply div_le_one_of_le₀ _ (by positivity)
    have hr : 0 ≤ R ^ 2 / δ := by positivity
    linarith only [hn,hr, show 4 * R ^ 2 / δ = 4 * (R ^ 2 / δ) by ring,
      show 2 * R ^ 2 / δ = 2 * (R ^ 2 / δ) by ring]

theorem law_transfer (hδ : 0 < δ) (hθ : InBox δ R θ) (ht : |τ| ≤ 1)
    (hn : 4 * R ^ 2 / δ ≤ n) (F : (Fin n → Label ℓ) → Graph n → ℝ)
    (hf : ∀ x g, F x g ∈ Set.Icc (0 : ℝ) 1)
    (hchange : law η τ F = law θ τ (fun x g => density η θ τ x g * F x g)) :
    law η τ F ^ 2 ≤ law θ τ F * law (n := n) θ τ (fun x g => density η θ τ x g ^ 2) := by
  rw [hchange, law_sum, law_sum, law_sum]
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul
  · exact fun y _ => mul_nonneg (weight_nonneg hδ hθ ht hn y) (hf _ _).1
  · exact fun y _ => mul_nonneg (weight_nonneg hδ hθ ht hn y) (sq_nonneg _)
  · intro y _
    obtain ⟨hp,hu⟩ := hf y.1 y.2
    simp only [mul_pow]
    rw [mul_mul_mul_comm (weight _ _ _) (F _ _), ← sq, mul_comm (F _ _)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (by rw [sq]; exact mul_le_of_le_one_right hp hu) (sq_nonneg _)) (sq_nonneg _)

theorem fit_union (hδ : 0 < δ) (hη : InBox δ R η) (ht : |τ| ≤ 1)
    (hn : 4 * R ^ 2 / δ ≤ n)
    (F : Param ℓ → (Fin n → Label ℓ) → Graph n → ℝ)
    (fit : Graph n → Param ℓ) (T : Finset (Param ℓ))
    (hf : ∀ θ ∈ T, ∀ x g, F θ x g ∈ Set.Icc (0 : ℝ) 1) (hfit : ∀ g, fit g ∈ T)
    (r : ℝ) :
    law η τ (fun x g => F (fit g) x g) ≤
      graphAvg η τ (fun g => if r < paramDistance (fit g) η then 1 else 0) +
      ∑ θ ∈ T.filter (fun θ => paramDistance θ η ≤ r), law η τ (F θ) := by
  let G (g : Graph n) : ℝ := if r < paramDistance (fit g) η then 1 else 0
  let S := T.filter (fun θ => paramDistance θ η ≤ r)
  change _ ≤ law η τ (fun _ => G) + ∑ θ ∈ S, law η τ (F θ)
  simp only [law_sum]
  rw [sum_comm (s := S), ← sum_add_distrib]
  apply sum_le_sum
  intro y _
  rw [← mul_sum, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (weight_nonneg hδ hη ht hn y)
  have hf₀ (θ : Param ℓ) (h : θ ∈ S) := (hf θ (mem_filter.mp h).1 y.1 y.2).1
  unfold G
  split
  · exact (hf _ (hfit _) _ _).2.trans (le_add_of_nonneg_right (sum_nonneg hf₀))
  · rename_i h
    rw [zero_add]
    exact single_le_sum hf₀ (mem_filter.mpr ⟨hfit _, le_of_not_gt h⟩)

/-- The same-graph transfer in Step 6, using the histogram estimator of
Lemma 17. F θ x g can be the failure probability conditional on the labels
x and graph g, averaging any other variables with common conditional law.
The estimate under the fixed comparison law is the input from Steps 1–5. -/
theorem fitted_failure_uniform [NeZero ℓ] {S : Set (Param ℓ)} (hδ : 0 < δ) (hR : δ ≤ R)
    (hbox : S.Nonempty) (hsub : ∀ θ ∈ S, InBox δ R θ) :
    ∃ (A : ℕ) (fit : ℕ → (Fin (2 * ℓ) → ℝ) → Param ℓ), 0 < A ∧
      (∀ n : ℕ, 0 < n → Measurable (fit n)) ∧
      ∀ (t M : ℝ), t < 1 → 0 < M → ∃ C H : ℝ, 0 < C ∧ 0 < H ∧
      ∀ᶠ n : ℕ in atTop, ∀ τ : ℝ, |τ| ≤ t → ∀ (η : Param ℓ), η ∈ S →
      ∀ (F : Param ℓ → (Fin n → Label ℓ) → Graph n → ℝ) (b : ℝ), 0 ≤ b →
      (∀ θ ∈ S, ∀ x g, F θ x g ∈ Set.Icc (0 : ℝ) 1) →
      (∀ θ ∈ S, paramDistance θ η ≤ C * √(log n / n) →
        law θ τ (F θ) ≤ b * (n : ℝ) ^ (-H)) →
      law η τ (fun x g => F (fit n (histogram ℓ g)) x g) ≤
        (C + A * √b) * (n : ℝ) ^ (-M) := by
  obtain ⟨A, fit, hA, hgrid, hfit⟩ := degree_fit hδ hR hbox hsub
  refine ⟨A, fit, hA, fun n hn => (hgrid n hn).1, fun t M ht hM => ?_⟩
  obtain ⟨C,hC,hCfit⟩ := hfit M hM
  obtain ⟨k,hk,hkfit⟩ := grid_density_uniform ℓ hδ (hδ.trans_le hR) t ht C
  let d := 2 * ℓ - 1
  let H := k + 2 * (M + d)
  refine ⟨C, H, hC, by unfold H; positivity, ?_⟩
  filter_upwards [hCfit, eventually_gt_atTop 0, tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (4 * R ^ 2 / δ))] with n htail hn hn'
  intro τ hτ η hη F b hb hF hfixed
  obtain ⟨_, T, hcard, hT, hmem⟩ := hgrid n hn
  let T' := T.filter (fun θ => paramDistance θ η ≤ C * √(log n / n))
  have hsize : (T'.card : ℝ) ≤ A * (n : ℝ) ^ (d : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast (card_filter_le _ _).trans hcard
  have hη' := hsub _ hη
  refine (fit_union hδ hη' (hτ.trans ht.le) hn' F (fun g => fit n (histogram ℓ g))
    T (fun θ hθ => hF _ (hT _ hθ)) (fun _ => hmem _) (C * √(log n / n))).trans ?_
  refine le_trans ?_ (grid_rate (n := n) (a := C) (H := H) (M := M) (k := k)
    (by exact_mod_cast hn) (by positivity) hb hsize le_rfl)
  apply add_le_add (htail η τ hη (hτ.trans ht.le))
  rw [← nsmul_eq_mul]
  apply sum_le_card_nsmul
  intro θ hθ
  obtain ⟨hθT, hd⟩ := mem_filter.mp hθ
  have hθS := hT θ hθT
  have hθ' := hsub _ hθS
  have hdist : dist η θ ≤ C * √(log n / n) := by
    rw [dist_comm]
    exact (paramDistance_bounds θ η).1.trans hd
  obtain ⟨hchange, hmoment⟩ := hkfit τ hτ n η θ hn hn' hη' hθ' hdist
  apply Real.le_sqrt_of_sq_le
  apply (law_transfer hδ hθ' (hτ.trans ht.le) hn' (F θ) (hF θ hθS) (hchange _)).trans
  have hnonneg : 0 ≤ law (n := n) θ τ (fun x g => density η θ τ x g ^ 2) := by
    rw [law_sum]
    exact sum_nonneg fun y _ => mul_nonneg (weight_nonneg hδ hθ' (hτ.trans ht.le) hn' y) (sq_nonneg _)
  exact mul_le_mul (hfixed θ hθS hd) hmoment hnonneg (by positivity)

/-- Specialization to a fixed interaction. -/
theorem fitted_failure [NeZero ℓ] {S : Set (Param ℓ)} (hδ : 0 < δ) (hR : δ ≤ R)
    (hbox : S.Nonempty) (hsub : ∀ θ ∈ S, InBox δ R θ) :
    ∃ (A : ℕ) (fit : ℕ → (Fin (2 * ℓ) → ℝ) → Param ℓ), 0 < A ∧
      (∀ n : ℕ, 0 < n → Measurable (fit n)) ∧
      ∀ (τ M : ℝ), |τ| < 1 → 0 < M → ∃ C H : ℝ, 0 < C ∧ 0 < H ∧
      ∀ᶠ n : ℕ in atTop, ∀ (η : Param ℓ), η ∈ S →
      ∀ (F : Param ℓ → (Fin n → Label ℓ) → Graph n → ℝ) (b : ℝ), 0 ≤ b →
      (∀ θ ∈ S, ∀ x g, F θ x g ∈ Set.Icc (0 : ℝ) 1) →
      (∀ θ ∈ S, paramDistance θ η ≤ C * √(log n / n) →
        law θ τ (F θ) ≤ b * (n : ℝ) ^ (-H)) →
      law η τ (fun x g => F (fit n (histogram ℓ g)) x g) ≤
        (C + A * √b) * (n : ℝ) ^ (-M) := by
  obtain ⟨A,fit,hA,hmeas,hfit⟩ := fitted_failure_uniform hδ hR hbox hsub
  refine ⟨A,fit,hA,hmeas,fun τ m ht hm => ?_⟩
  obtain ⟨C,H,hC,hH,hh⟩ := hfit |τ| m ht hm
  refine ⟨C,H,hC,hH,?_⟩
  filter_upwards [hh] with n h
  exact h τ le_rfl

end
end GraphClustering.Path

