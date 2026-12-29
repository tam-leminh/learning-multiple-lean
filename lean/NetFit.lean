module

public import NetFitAccuracy
public import NetFitPoly
public import PathWalkFitGrid

/-! An arithmetic estimator for the first 2ℓ empirical degree frequencies.
The enlargement allows exact rounding of the residual simplex weight.
The fit, its grid and its expression bound are independent of confidence. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset Filter
namespace GraphClustering.NetFit

open Degree Path.Basis

variable {ℓ : ℕ} [NeZero ℓ] {δ R : ℝ}

theorem fit_grid (hδ : 0 < δ) (hR : δ ≤ R)
    (hbox : {η : Param ℓ | InBox δ R η}.Nonempty) :
    FitGrid {ξ : Param ℓ | InBox (δ/2) (R+1) ξ}
      ((scale δ R * scale δ R) ^ (2*ℓ - 1)) (fit δ R) := by
  classical
  obtain ⟨η, hη⟩ := hbox
  intro n hn
  let d := scale δ R
  let T := (univ : Finset (Index ℓ d n)).image (point (d*n))
  refine ⟨fit_measurable δ R hn, T.filter (InBox (δ/2) (R+1)), ?_,
    fun _ h => (mem_filter.mp h).2, fun z => ?_⟩
  · refine (card_filter_le _ _).trans (card_image_le.trans ?_)
    rw [card_univ, code_card, ← mul_assoc, mul_pow]
  · obtain ⟨hb, ⟨i,hi⟩, _⟩ := fit_spec hδ hR hn z (η := η) hη
    exact mem_filter.mpr ⟨mem_image.mpr ⟨i, mem_univ _, hi.symm⟩, hb⟩

/-- Equation (31) for the polynomial estimator certified by
`fit_certificate`, with the estimator taking values in the enlarged box. -/
theorem fit_estimation (hδ : 0 < δ) (hR : δ ≤ R)
    (hbox : {η : Param ℓ | InBox δ R η}.Nonempty) :
    ∃ A : ℕ, 0 < A ∧ FitGrid {ξ : Param ℓ | InBox (δ/2) (R+1) ξ} A (fit δ R) ∧
      ∀ M : ℝ, 0 < M → ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ (η : Param ℓ) (τ : ℝ),
      InBox δ R η → |τ| ≤ 1 →
      graphAvg (n := n) η τ (fun g =>
        if C * Real.sqrt (Real.log n / n) < paramDistance (fit δ R n (histogram ℓ g)) η
        then 1 else 0) ≤ C * (n : ℝ) ^ (-M) := by
  have := scale_pos δ R
  exact ⟨_, by positivity, fit_grid hδ hR hbox, fit_tail hδ hR⟩

end GraphClustering.NetFit
end
