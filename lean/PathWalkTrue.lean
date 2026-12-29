module

public import PathWalkFit

/-! Appendix N, Lean Lemma 18, equation (38) at the true degree law.
Direct use of the uniform sampler estimate keeps the constants independent
of the population, including its degree law and interaction. -/

@[expose] public section
noncomputable section
namespace GraphClustering.Path.Basis

open MeasureTheory Filter Real Degree LocalLaw PairTest

variable {ℓ : ℕ} [NeZero ℓ] {δ R B₀ B₁ B₂ ρ G d : ℝ}

theorem walk_true (hδ : 0 < δ) (hR : δ ≤ R) (hρ : 0 < ρ)
    (hB₀ : B₀ < B₁) (hB₁ : B₁ < B₂) (hB₂ : 0 < B₂) (hB₂' : B₂ < 1)
    (hG : 0 < G) (hd : 0 < d) (Λ : ℝ) (hwalk : WalkMoments ℓ δ R B₂ G ρ)
    {m : ℝ} (hm : 0 < m) :
    ∃ D c : ℝ, 0 < D ∧ 0 < c ∧
      ∀ᶠ n : ℕ in atTop, ∀ P : Population ℓ, InBox δ R P.η →
      |P.τ| ≤ 1 - ρ → P.B ≤ B₀ → P.ν ^ 2 * P.Phi ≤ Λ →
      let f := fun _ : Graph n => P.η
      IsProbabilityMeasure (walkLaw P f) ∧
      (walkLaw P f).real (walkSuccess P f B₁ B₂ G d D c)ᶜ ≤ 95 * (n:ℝ)^(-m) := by
  obtain ⟨b,hb,hu⟩ := uniform_raw_sampler (ι := Candidate) (ℓ := ℓ) hδ hR hm
  obtain ⟨D,c,W,hD,hc,hW,hw⟩ := hwalk b hb
  obtain ⟨K,hK,hcut⟩ := cutoff_growth hB₂ hB₂'
  let D' := max D (max (√(16 + R * 16 / (1-B₂))) (√Λ / exp (-R)))
  have hDD : D ≤ D' := le_max_left _ _
  have hD' : 0 ≤ D' := hD.trans hDD
  have hd' : 0 < min d (G/2) := lt_min hd (by positivity)
  refine ⟨D'+1,1+c,by positivity,by positivity,?_⟩
  filter_upwards [hw, hu W G K hW hK, fit_eventually hd' (show 0 < 1+c by positivity) 0,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (4*R^2/δ)),
    eventually_gt_atTop 0] with n hmeans hr hsmall hn hn₀
  intro P hη hτ hp hΛ f
  have hprob : IsProbabilityMeasure (walkLaw P f) :=
    walkLaw_prob hδ hη (fun _ => hη) hn
  refine ⟨hprob, ?_⟩
  have hp' := (hp.trans hB₀.le).trans hB₁.le
  obtain ⟨hs,hsd,hνd,hlam⟩ := generating_calibration P hδ hη
    (sub_lt_self 1 hρ) hτ hB₂' hp' hΛ
  obtain ⟨hL,hLn,hmin⟩ := walkCutoff_spec n hB₂ hB₂'
  obtain ⟨hmean,hloss⟩ := hmeans P.η P.τ hη hτ (P.graph_level.trans_le hp')
    P.b P.support (walkCutoff n B₂) hL hLn hmin
  let e := walkFamily P.η P.η B₁ G d
  have he := walkFamily_bounds (η := P.η) hδ hη hG
    (show B₁ + |cg P.η - cg P.η| ≤ B₂ by simpa using hB₁.le) d
  have ht : 0 < min 1 (√(B₂ / cg P.η)) :=
    lt_min zero_lt_one (sqrt_pos.mpr (div_pos hB₂ (cg_pos hδ hη)))
  have hraw := hr P.η P.τ hη P.interaction.le P.b (walkCutoff n B₂) _
    (hcut _ _ hn₀ hmin) ht hloss (fromTriple P.η P.triple) e D' c hD'
    (fun i => (he i).2) ((hmean e (fun i => (he i).2)).enlarge hDD)
  have hsame : walkLaw P f = vertexLaw n P.η P.τ P.b := rfl
  rw [← hsame] at hraw
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) hraw
  intro v hbad hgood
  apply hbad
  apply walkSuccess_of_family
  have hpos : 0 ≤ (1+c) * scale n := by unfold scale; positivity
  have hbound : max (√(16 + R * 16 / (1-B₂))) (√Λ / exp (-R)) ≤ D'+1 :=
    (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
  exact raw_to_mixed hd' hpos hsmall.2 (fun i => (he i).1) hs
    (hsd.trans ((le_max_left _ _).trans hbound)) P.strength.le
    (hνd.trans ((le_max_right _ _).trans hbound)) hlam
    (by simpa only [sub_self, norm_zero] using hpos) hgood

/-- The success probability at the true degree law, with the same
candidate event and cutoff conventions as `fitted_walk_bounds`. -/
theorem true_walk_bounds (hδ : 0 < δ) (hR : δ ≤ R) :
    ∀ B₀ B₁ B₂ ρ G d Λ m : ℝ, 0 ≤ B₀ → B₀ < B₁ → B₁ < B₂ → B₂ < 1 →
      0 < ρ → 0 < G → 0 < d → 0 < m → WalkMoments ℓ δ R B₂ G ρ →
    ∃ D c : ℝ, 0 < D ∧ 0 < c ∧
    ∀ᶠ n : ℕ in atTop, ∀ P : Population ℓ, InBox δ R P.η → |P.τ| ≤ 1 - ρ →
      P.B ≤ B₀ → P.ν^2 * P.Phi ≤ Λ →
      let θ := fun _ : Graph n => P.η
      IsProbabilityMeasure (walkLaw P θ) ∧
      MeasurableSet (walkSuccess P θ B₁ B₂ G d D c) ∧
      1 - 95 * (n : ℝ)^(-m) ≤
        (walkLaw P θ).real (walkSuccess P θ B₁ B₂ G d D c) := by
  intro B₀ B₁ B₂ ρ G d Λ m h₀ h₁ h₂ hB hρ hG hd hm hw
  obtain ⟨D,c,hD,hc,h⟩ := walk_true hδ hR hρ h₁ h₂ (h₀.trans_lt (h₁.trans h₂))
    hB hG hd Λ hw hm
  refine ⟨D,c,hD,hc,?_⟩
  filter_upwards [h] with n hn
  intro P hη hτ hp hΛ θ
  obtain ⟨hprob,hfail⟩ := hn P hη hτ hp hΛ
  have hmeas := walkSuccess_measurable P θ B₁ B₂ G d D c
  refine ⟨hprob,hmeas,?_⟩
  rw [measureReal_compl hmeas, probReal_univ] at hfail
  linarith only [hfail]

end GraphClustering.Path.Basis
end
