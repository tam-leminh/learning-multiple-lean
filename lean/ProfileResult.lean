module

public import ProfileForward
public import ProfileInverseLipschitz
public import ProfileDistinct

/-! Lemma 19, including both outputs of the map (η,e) ↦ (η,f). -/
@[expose] public section
noncomputable section
namespace GraphClustering.Degree

variable {ℓ : ℕ} [NeZero ℓ] {δ R τ₀ τ B : ℝ}

/-- The maximum product metric, with the full ℓ² distance on profiles. -/
def profileDistance (η : Param ℓ) (e : Triple ℓ) (η' : Param ℓ) (e' : Triple ℓ) : ℝ :=
  max (dist η η') (Real.sqrt (∑' i, (profile η e i - profile η' e' i)^2))

/-- Lemma 19. Both Lipschitz bounds are uniform in the degree law.
The overlap bound compares two triples with the same degree law. -/
theorem profile_geometry (hδ : 0 < δ) (hR : δ ≤ R) (ht : 0 < τ₀) (ht' : τ₀ ≤ τ)
    (hτ : τ < 1) (hB : B < 1) :
    (∃ C : ℝ, 0 < C ∧ ∀ (η η' : Param ℓ) (e e' : Triple ℓ),
      InBox δ R η → InBox δ R η' → Admissible η τ B e → Admissible η' τ B e' →
      τ₀ ≤ |e.2.2| → τ₀ ≤ |e'.2.2| →
      profileDistance η e η' e' ≤ C * dist (η,e) (η',e') ∧
      dist (η,e) (η',e') ≤ C * profileDistance η e η' e') ∧
    ∃ c : ℝ, 0 < c ∧ ∀ (η : Param ℓ), InBox δ R η →
      ∀ e e', Admissible η τ B e → Admissible η τ B e' →
      c ≤ ∑' i, profile η e i * profile η e' i := by
  refine ⟨?_, profile_uniform_positive hδ (hδ.le.trans hR) (ht.le.trans ht') hτ hB⟩
  obtain ⟨U, _, hu⟩ := profile_lipschitz (ℓ:=ℓ) hδ hR hτ hB
  obtain ⟨V, _, hv⟩ := profile_inverse_max (ℓ:=ℓ) hδ R ht hτ hB
  let C := max 1 (max U V)
  have hc : 1 ≤ C := le_max_left _ _
  refine ⟨C, zero_lt_one.trans_le hc, ?_⟩
  intro η η' e e' hη hη' he he' hx hx'
  constructor
  · apply max_le
    · exact (show dist η η' ≤ dist (η,e) (η',e') by
        rw [Prod.dist_eq]; exact le_max_left _ _).trans
        (le_mul_of_one_le_left dist_nonneg hc)
    · exact (hu _ _ _ _ hη hη' he he').trans
        (mul_le_mul_of_nonneg_right ((le_max_left U V).trans (le_max_right _ _)) dist_nonneg)
  · exact (hv _ _ _ _ hη hη' he he' hx hx').trans
      (mul_le_mul_of_nonneg_right ((le_max_right U V).trans (le_max_right _ _))
        (dist_nonneg.trans (le_max_left _ _)))

end GraphClustering.Degree
end
