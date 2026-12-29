module

public import PathWalkFitCandidates
public import PathMatrixTransfer

/-! Uniform profile control for the arithmetic implementation of Lemma 18.
The fitted norm bound uses the full geometric series and is independent of
the lower norm cutoff. -/

@[expose] public section
noncomputable section
namespace GraphClustering.Path.Basis

open Filter Real Degree LocalLaw
open scoped RealInnerProductSpace

/-- The vertex term costs at most G² and the two endpoints cost G⁴. -/
theorem profile_sq_bound {ℓ : ℕ} [NeZero ℓ] {δ R B G : ℝ} {θ : Param ℓ} {e : Candidate}
    (hδ : 0 < δ) (hθ : InBox δ R θ) (h₀ : 0 ≤ B) (hB : B < 1) (hG : 0 < G)
    (he : MainControlled θ G B e) :
    ‖vector θ e‖^2 ≤ G^2 + R * G^4 / (1 - B) := by
  rw [← real_inner_self_eq_norm_sq, vector_inner_expansion hδ hθ hB he he]
  refine add_le_add ((le_abs_self _).trans ?_) ((le_abs_self _).trans ?_)
  · have hs := (mass_hasSum hθ).mul_right (G^2)
    rw [one_mul] at hs
    rw [diagonalTerm, ← Real.norm_eq_abs]
    refine tsum_of_norm_bounded hs fun k => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (mass_pos hδ hθ k), abs_mul, sq]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (he.g_le k) (he.g_le k) (abs_nonneg _) hG.le) (mass_pos hδ hθ k).le
  · rw [← Real.norm_eq_abs, div_eq_mul_inv]
    refine tsum_of_norm_bounded ((hasSum_geometric_of_lt_one h₀ hB).mul_left (R*G^4))
      fun j => ?_
    rw [Real.norm_eq_abs]
    exact pathTerm_bound hδ hθ he he j

/-- One constant controls the feature strength and all eligible raw profiles
at every sufficiently close fit, including the true degree parameter. -/
theorem profiles_bounded {ℓ : ℕ} [NeZero ℓ] {δ R B₀ B₁ B₂ G : ℝ}
    (hδ : 0 < δ) (hR : δ ≤ R) (h₀ : 0 ≤ B₀) (h₁ : B₀ < B₁)
    (h₂ : B₁ < B₂) (hB : B₂ < 1) (hG : 0 < G) (C Λ : ℝ) :
    ∃ K : ℝ, 2 ≤ K ∧ ∀ᶠ n : ℕ in atTop, ∀ P : Population ℓ, InBox δ R P.η →
      P.B ≤ B₀ → P.ν^2*P.Phi ≤ Λ → ∀ θ : Param ℓ, InBox δ R θ →
      paramDistance θ P.η ≤ C*√(log n/n) → P.ν ≤ K ∧
      ∀ (d : ℝ) (e : Candidate), Eligible P.η θ B₁ G d e → ‖vector θ e‖ ≤ K := by
  let T := G^2 + R * G^4 / (1 - B₂)
  have hT : 0 ≤ T := by
    have := hδ.trans_le hR
    have := sub_pos.mpr hB
    unfold T
    positivity
  refine ⟨max (√Λ / exp (-R)) (2 + T),
    (le_add_of_nonneg_right hT).trans (le_max_right _ _), ?_⟩
  obtain ⟨L,hL,hlip⟩ := rate_lipschitz ℓ hδ R
  filter_upwards [fit_eventually (sqrt_pos.mpr (sub_pos.mpr h₂)) zero_lt_one (L*C)]
    with n hn
  intro P hη hP hΛ θ hθ hfit
  have hsub := hP.trans (h₁.trans h₂).le
  have hν := (generating_calibration P hδ hη P.interaction le_rfl hB hsub hΛ).2.2.1
  refine ⟨hν.trans (le_max_left _ _), ?_⟩
  intro d e he
  have hnear : B₁ + |cg P.η - cg θ| ≤ B₂ := by
    have hd := (paramDistance_bounds θ P.η).1.trans hfit
    have hm := (hlip θ P.η hθ hη).1.trans (mul_le_mul_of_nonneg_left hd hL)
    have hs := (hn.1.trans hn.2).trans_eq (sq_sqrt (sub_nonneg.mpr h₂.le))
    rw [mul_assoc L C] at hs
    rw [abs_sub_comm]
    linarith only [hm, hs]
  have hc : MainControlled θ G B₂ e := ⟨he.1.g, he.1.h, he.1.t,
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)).trans
      (cutoff_transfer he.1.t he.2.2 hnear)⟩
  have hv : ‖vector θ e‖^2 ≤ T :=
    profile_sq_bound hδ hθ (h₀.trans (h₁.trans h₂).le) hB hG hc
  exact le_trans (by nlinarith only [hv, sq_nonneg (‖vector θ e‖ - 1), hT]) (le_max_right _ _)

end GraphClustering.Path.Basis
end
