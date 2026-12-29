module

public import PathWalkFitGrid

/-! The block estimate with the same estimator as in the finite grid
bound, stated on the actual probability space of the fitted experiment. -/

@[expose] public section
noncomputable section
namespace GraphClustering.Path.Basis

open MeasureTheory Filter Real Degree LocalLaw PairTest

variable {n ℓ : ℕ} {δ R : ℝ}

theorem MeanBounds.enlarge {ι : Type*} {η : Param ℓ} {Q : Fin ℓ → Measure ℝ} {L : ℕ}
    {τ D D' c : ℝ} {s : Candidate} {e : ι → Candidate}
    (h : MeanBounds n η τ Q L s e D c) (hd : D ≤ D') :
    MeanBounds n η τ Q L s e D' c :=
  ⟨h.first, h.mixed, fun i => (h.second i).trans hd, fun i => (h.fourth i).trans hd,
    fun i => (h.trace4 i).trans hd⟩

variable [NeZero ℓ]

/-- Strengthening of fitted_paths_of_blocks with the grid membership,
the degree fit accuracy and the law of the posterior and loading draws.
One estimator works at every failure exponent and every cutoff. -/
theorem walk_grid_blocks {S : Set (Param ℓ)} (hδ : 0 < δ) (hR : δ ≤ R)
    (hbox : S.Nonempty) (hsub : ∀ θ ∈ S, InBox δ R θ) :
    ∃ (A : ℕ) (fit : ℕ → (Fin (2 * ℓ) → ℝ) → Param ℓ), 0 < A ∧ FitGrid S A fit ∧
      ∀ (t m : ℝ), t < 1 → 0 < m → ∃ (C : ℝ) (b : ℕ), 0 < C ∧ 0 < b ∧
      ∀ (K d c D W G B₂ : ℝ), 0 ≤ K → 0 < d → 0 ≤ c → 0 ≤ D → 0 ≤ W →
      0 < B₂ → B₂ < 1 →
      ∀ᶠ n : ℕ in atTop, ∀ P : Population ℓ, |P.τ| ≤ t → P.η ∈ S →
      let f := fun g : Graph n => fit n (histogram ℓ g)
      IsProbabilityMeasure (walkLaw P f) ∧
      graphAvg P.η P.τ (fun g => if C * √(log n / n) < paramDistance (f g) P.η
        then 1 else 0) ≤ C * (n : ℝ)^(-m) ∧
      ∀ (s : Param ℓ → Candidate) (e : Param ℓ → Candidate → Candidate) (L : ℕ),
      (1 < L → 1 < (n:ℝ) * B₂^(3*(L-1))) →
      0 < ‖vector P.η (s P.η)‖ → ‖vector P.η (s P.η)‖ ≤ D + 1 →
      P.ν ≤ D + 1 → P.ν * ‖vector P.η (s P.η)‖ = √(P.ν^2 * P.Phi) →
      (∀ θ ∈ S, paramDistance θ P.η ≤ C * √(log n / n) →
        (∀ i, 2 * d ≤ ‖vector θ (e θ i)‖) ∧
        ‖vector θ (s θ) - vector P.η (s P.η)‖ ≤ K * paramDistance θ P.η ∧
        MeanBounds n θ P.τ P.b L (s θ) (e θ) D c ∧
        ∃ t₀ : ℝ, 0 < t₀ ∧ (∀ i, Bounded t₀ G (e θ i)) ∧
          ∀ z ∈ orders, LossBounds n θ P.τ P.b z.1 z.2 (degreeCutoff n) L t₀ b W) →
      (walkLaw P f).real {v | ¬ mixedEvent P.η (f v.1.2.1) L (s P.η) (e (f v.1.2.1))
        P.ν (P.ν^2 * P.Phi) (D+1) d (1+c) v} ≤
        (C + A * √95) * (n : ℝ) ^ (-m) := by
  obtain ⟨A,fit,hA,hgrid,hfit⟩ := walk_grid_transfer hδ hR hbox hsub
  refine ⟨A,fit,hA,hgrid,fun t m ht hm => ?_⟩
  obtain ⟨C,H,hC,hH,hf⟩ := hfit t m ht hm
  obtain ⟨b,hb,hu⟩ := uniform_raw_sampler (ι := Candidate) (ℓ := ℓ) hδ hR hH
  refine ⟨C,b,hC,hb,fun K d c D W G B₂ hK hd hc hD hW hB hB' => ?_⟩
  obtain ⟨J,hJ,hcut⟩ := cutoff_growth hB hB'
  filter_upwards [hf, hu W G J hW hJ, fit_eventually hd (show 0 < 1+c by positivity) (K*C),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (2*R^2/δ)),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (4*R^2/δ)),
    eventually_gt_atTop 0] with n hn hr hsmall hn' hn'' hn₀
  intro P hτ hη f
  have hfbox (g : Graph n) : InBox δ R (f g) := hsub _ (hgrid.mem hn₀ _)
  obtain ⟨hacc, hmain⟩ := hn P.τ hτ P.η hη
  refine ⟨walkLaw_prob hδ (hsub _ hη) hfbox hn'', hacc, ?_⟩
  intro s e L hL hs hsd hνd hlam h
  have hmeas := mixedEvent_measurable_fit P.η f (fun _ => L) (fun _ => s P.η)
    (fun g => e (f g)) P.ν (P.ν^2 * P.Phi) (D+1) d (1+c)
  refine (walkLaw_real hδ (hsub _ hη) hfbox hn'' hmeas.compl).trans_le ?_
  apply hmain (fun θ => failure P.b (mixedEvent P.η θ L (s P.η) (e θ)
    P.ν (P.ν^2 * P.Phi) (D+1) d (1+c))) (fun _ _ => failure_bounds P.b _)
  intro θ hθ hnear
  obtain ⟨hl,hk,hmean,t₀,ht₀,he,hloss⟩ := h θ hθ hnear
  have hraw := hr θ P.τ (hsub θ hθ) P.interaction.le P.b L t₀
    (hcut n L hn₀ hL) ht₀ hloss (s θ) (e θ) D c hD he hmean
  rw [raw_failure_real hδ (hsub θ hθ) P.interaction.le hn'] at hraw
  refine le_trans ?_ hraw
  apply Expect_mono (jointMass_nonneg hδ (hsub _ hθ) P.interaction.le hn')
  intro x g j
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro a hbad hgood
  apply hbad
  have hdiff := hk.trans (mul_le_mul_of_nonneg_left hnear hK)
  rw [← mul_assoc] at hdiff
  exact raw_to_mixed hd (mul_nonneg (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    hsmall.2 hl hs hsd P.strength.le hνd hlam (hdiff.trans hsmall.1) hgood

end GraphClustering.Path.Basis
end
