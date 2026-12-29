module

public import NetFit

/-! Finite-grid change of law for a specified estimator. The set of true
laws may be strictly smaller than the box containing the grid. This
allows deterministic rounding with a residual simplex coordinate. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset Filter
namespace GraphClustering.NetFit

open MeasureTheory Real Degree LocalLaw PairTest GraphClustering.Path GraphClustering.Path.Basis

variable {ℓ : ℕ} [NeZero ℓ] {δ R : ℝ}

theorem transfer {truth : Param ℓ → Prop} {A : ℕ}
    {est : ℕ → (Fin (2*ℓ) → ℝ) → Param ℓ}
    (hδ : 0 < δ) (hR : δ ≤ R) (hsub : ∀ η, truth η → InBox δ R η)
    (hgrid : FitGrid {ξ | InBox δ R ξ} A est)
    (hfit : ∀ M : ℝ, 0 < M → ∃ C : ℝ, 0 < C ∧
      ∀ᶠ n : ℕ in atTop, ∀ (η : Param ℓ) (τ : ℝ), truth η → |τ| ≤ 1 →
      graphAvg (n := n) η τ (fun g =>
        if C * √(log n / n) < paramDistance (est n (histogram ℓ g)) η
        then 1 else 0) ≤ C * (n : ℝ)^(-M))
    (t M : ℝ) (ht : t < 1) (hM : 0 < M) :
    ∃ C H : ℝ, 0 < C ∧ 0 < H ∧
      ∀ᶠ n : ℕ in atTop, ∀ τ : ℝ, |τ| ≤ t → ∀ (η : Param ℓ), truth η →
      let f := fun g : Graph n => est n (histogram ℓ g)
      ∀ F : Param ℓ → JointTest ℓ n,
      (∀ θ, InBox δ R θ → ∀ x g h, F θ x g h ∈ Set.Icc (0 : ℝ) 1) →
      (∀ θ, InBox δ R θ → paramDistance θ η ≤ C * √(log n / n) →
        Expect (jointMass θ τ) (F θ) ≤ 95 * (n : ℝ) ^ (-H)) →
      Expect (fittedMass η τ f) (fun x g h => F (f g) x g h) ≤
        (C + A * √95) * (n : ℝ) ^ (-M) := by
  obtain ⟨C,hC,hCfit⟩ := hfit M hM
  obtain ⟨k,hk,hkfit⟩ := grid_density_uniform ℓ hδ (hδ.trans_le hR) t ht C
  let d := 2 * ℓ - 1
  let H := k + 2 * (M + d)
  refine ⟨C,H,hC,by unfold H; positivity,?_⟩
  filter_upwards [hCfit, eventually_gt_atTop 0, tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (4 * R ^ 2 / δ))] with n htail hn hn'
  intro τ hτ η hη f
  have ht' := hτ.trans ht.le
  have htail' := htail η τ hη ht'
  intro F hF hfixed
  obtain ⟨_, T, hcard, hT, hmem⟩ := hgrid n hn
  let T' := T.filter (fun θ => paramDistance θ η ≤ C * √(log n / n))
  have hsize : (T'.card : ℝ) ≤ A * (n : ℝ) ^ (d : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast (card_filter_le _ _).trans hcard
  let G := fun θ => posteriorTest θ (F θ)
  have hG θ (hθ : InBox δ R θ) := posteriorTest_bounds hδ hθ _ (hF θ hθ)
  have hη' := hsub _ hη
  rw [fitted_expect]
  refine (fit_union hδ hη' ht' hn' G f T
    (fun θ hθ => hG _ (hT _ hθ)) (fun _ => hmem _) (C * √(log n / n))).trans ?_
  refine le_trans ?_ (grid_rate (n := n) (a := C) (H := H) (M := M) (k := k)
    (by exact_mod_cast hn) (by positivity) (by norm_num : (0:ℝ) ≤ 95) hsize le_rfl)
  apply add_le_add htail'
  rw [← nsmul_eq_mul]
  apply sum_le_card_nsmul
  intro ξ hξ
  obtain ⟨hξT, hd⟩ := mem_filter.mp hξ
  have hξ' : InBox δ R ξ := hT ξ hξT
  have hdist : dist η ξ ≤ C * √(log n / n) := by
    rw [dist_comm]
    exact (paramDistance_bounds ξ η).1.trans hd
  obtain ⟨hchange, hmoment⟩ := hkfit τ hτ n η ξ hn hn' hη' hξ' hdist
  apply Real.le_sqrt_of_sq_le
  apply (law_transfer hδ hξ' ht' hn' (G ξ) (hG ξ hξ') (hchange _)).trans
  have hnn : 0 ≤ law (n := n) ξ τ (fun x g => density η ξ τ x g ^ 2) := by
    rw [law_sum]
    exact sum_nonneg fun y _ => mul_nonneg (weight_nonneg hδ hξ' ht' hn' y) (sq_nonneg _)
  exact mul_le_mul ((fixed_expect ξ τ (F ξ)).trans_le (hfixed ξ hξ' hd)) hmoment hnn
    (by positivity)

end GraphClustering.NetFit
end
