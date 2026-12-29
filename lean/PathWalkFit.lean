module

public import PathWalkFitBlocks
public import PathWalkTarget

/-! Appendix N, Lean Lemma 18. From uniform walk means and deletion moments
at the comparison laws to (38) for every eligible candidate at once. -/

@[expose] public section
noncomputable section
namespace GraphClustering.Path.Basis

open MeasureTheory Filter Real Degree LocalLaw PairTest

variable {ℓ n : ℕ} {δ R B₀ B₁ B₂ ρ G d Λ : ℝ}

/-- The event in (38) uses every eligible pair, with eligibility tested
at the fitted degree law and at the true law as in Lemma 18. -/
def walkSuccess (P : Population ℓ) (θ : Graph n → Param ℓ) (B₁ B₂ G d D c : ℝ) :
    Set (Vertex n ℓ) :=
  {v | let ξ := θ v.1.2.1
       mixedEvent P.η ξ (walkCutoff n B₂) (fromTriple P.η P.triple)
         (fun e : {i // Eligible P.η ξ B₁ G d i} => e.val)
         P.ν (P.ν^2 * P.Phi) D (min d (G/2)) c v}

theorem walkSuccess_measurable (P : Population ℓ) (θ : Graph n → Param ℓ) (B₁ B₂ G d D c : ℝ) :
    MeasurableSet (walkSuccess P θ B₁ B₂ G d D c) := by
  apply measurable_loading_fibers
  intro x g h
  let e := fun i : {i // Eligible P.η (θ g) B₁ G d i} => i.val
  exact mixedBounds_closed (graphMatrices (θ g) g h (walkCutoff n B₂) e)
    (continuous_vertexSignal x) (vector P.η (fromTriple P.η P.triple))
    (fun i => vector (θ g) (e i)) P.ν (P.ν^2 * P.Phi) D (min d (G/2)) (c * scale n)

theorem walkSuccess_of_family (P : Population ℓ) (θ : Graph n → Param ℓ)
    (B₁ B₂ G d D c : ℝ) (v : Vertex n ℓ)
    (h : mixedEvent P.η (θ v.1.2.1) (walkCutoff n B₂) (fromTriple P.η P.triple)
        (walkFamily P.η (θ v.1.2.1) B₁ G d) P.ν (P.ν^2 * P.Phi) D (min d (G/2)) c v) :
    v ∈ walkSuccess P θ B₁ B₂ G d D c := by
  let ξ := θ v.1.2.1
  let I := {i // Eligible P.η ξ B₁ G d i}
  have he : (fun i : I => i.val) = fun i => walkFamily P.η ξ B₁ G d i.val :=
    funext fun i => (walkFamily_eq i.property).symm
  change mixedEvent P.η ξ (walkCutoff n B₂) (fromTriple P.η P.triple) (fun i : I => i.val)
    P.ν (P.ν^2 * P.Phi) D (min d (G/2)) c v
  rw [he]
  exact ⟨fun i => h.z i.val, fun i => h.positive i.val, fun i => h.symm i.val,
    fun i => h.trace i.val, fun i => h.openForm i.val, fun i j => h.mixed i.val j.val,
    fun i => h.moments i.val⟩

private theorem sample_small (D : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, D * √(log n / n) ≤ ε := by
  filter_upwards [fit_eventually (sqrt_pos.mpr hε) zero_lt_one D] with n hn
  exact (hn.1.trans hn.2).trans_eq (sq_sqrt hε.le)

private theorem fit_comparisons (ℓ : ℕ) [NeZero ℓ] (hδ : 0 < δ) (R C : ℝ)
    (hB : B₁ < B₂) :
    ∀ᶠ n : ℕ in atTop, ∀ η θ : Param ℓ, InBox δ R η → InBox δ R θ →
      paramDistance θ η ≤ C * √(log n / n) →
      (ℓ : ℝ) * 2 * dist θ η ≤ 1/2 ∧ B₁ + |cg η - cg θ| ≤ B₂ := by
  obtain ⟨K,hK,hk⟩ := rate_lipschitz ℓ hδ R
  filter_upwards [sample_small (ℓ * 2 * C) (by norm_num : (0 : ℝ) < 1/2),
    sample_small (K*C) (sub_pos.mpr hB)] with n hl hc
  intro η θ hη hθ hn
  have hd := (paramDistance_bounds θ η).1.trans hn
  rw [mul_assoc _ C] at hl hc
  refine ⟨(mul_le_mul_of_nonneg_left hd (by positivity)).trans hl, ?_⟩
  have hm := (hk θ η hθ hη).1.trans ((mul_le_mul_of_nonneg_left hd hK).trans hc)
  rw [abs_sub_comm]
  linarith only [hm]

variable [NeZero ℓ]

/-- The fitted version of (38). The failure exponent, support bounds and
cutoff constants are all chosen after the estimator. The law may vary with
n and all degree functions meeting the stated bounds are tested together. -/
theorem fitted_walk_bounds {S : Set (Param ℓ)} (hδ : 0 < δ) (hR : δ ≤ R)
    (hbox : S.Nonempty) (hsub : ∀ θ ∈ S, InBox δ R θ) :
    ∃ (A : ℕ) (fit : ℕ → (Fin (2 * ℓ) → ℝ) → Param ℓ), 0 < A ∧ FitGrid S A fit ∧
    ∀ B₀ B₁ B₂ ρ G d Λ m : ℝ, 0 ≤ B₀ → B₀ < B₁ → B₁ < B₂ → B₂ < 1 →
      0 < ρ → 0 < G → 0 < d → 0 < m → WalkMoments ℓ δ R B₂ G ρ →
    ∃ C D c : ℝ, 0 < C ∧ 0 < D ∧ 0 < c ∧
    ∀ᶠ n : ℕ in atTop, ∀ P : Population ℓ, P.η ∈ S → |P.τ| ≤ 1 - ρ →
      P.B ≤ B₀ → P.ν^2 * P.Phi ≤ Λ →
      let θ := fun g : Graph n => fit n (histogram ℓ g)
      IsProbabilityMeasure (walkLaw P θ) ∧
      graphAvg P.η P.τ (fun g => if C * √(log n / n) < paramDistance (θ g) P.η
        then 1 else 0) ≤ C * (n : ℝ)^(-m) ∧
      MeasurableSet (walkSuccess P θ B₁ B₂ G d D c) ∧
      1 - (C + A * √95) * (n : ℝ)^(-m) ≤
        (walkLaw P θ).real (walkSuccess P θ B₁ B₂ G d D c) := by
  obtain ⟨A,fit,hA,hgrid,hfit⟩ := walk_grid_blocks hδ hR hbox hsub
  refine ⟨A,fit,hA,hgrid,?_⟩
  intro B₀ B₁ B₂ ρ G d Λ m h₀ h₁ h₂ hB hρ hG hd hm hmom
  have hpos : 0 < B₂ := h₀.trans_lt (h₁.trans h₂)
  have ht : 1 - ρ < 1 := sub_lt_self _ hρ
  obtain ⟨C,b,hC,hb,hmain⟩ := hfit (1-ρ) m ht hm
  obtain ⟨D,c,W,hD,hc,hW,hwalk⟩ := hmom b hb
  obtain ⟨K,hK,hlip⟩ := generating_transport ℓ hδ hR ht hB
  let M := max D (max (√(16 + R * 16 / (1-B₂))) (√Λ / exp (-R)))
  have hDM : D ≤ M := le_max_left _ _
  have hM := hD.trans hDM
  have hd' : 0 < min d (G/2) := lt_min hd (half_pos hG)
  refine ⟨C,M+1,1+c,hC,by positivity,by positivity,?_⟩
  filter_upwards [hmain K _ c M W G B₂ hK hd' hc hM hW hpos hB, hwalk,
    fit_comparisons ℓ hδ R C h₂] with n hn hw hcomp
  intro P hη hτ hp hΛ θ
  obtain ⟨hprob,hacc,hbound⟩ := hn P hτ hη
  have hmeas := walkSuccess_measurable P θ B₁ B₂ G d (M+1) (1+c)
  refine ⟨hprob,hacc,hmeas,?_⟩
  have hη' := hsub P.η hη
  have hB' := hp.trans (h₁.trans h₂).le
  obtain ⟨hs,hsd,hν,hcal⟩ := generating_calibration P hδ hη' ht hτ hB hB' hΛ
  have hsu : ‖vector P.η (fromTriple P.η P.triple)‖ ≤ M :=
    hsd.trans ((le_max_left _ _).trans (le_max_right _ _))
  have hνu : P.ν ≤ M := hν.trans ((le_max_right _ _).trans (le_max_right _ _))
  have hM' : M ≤ M+1 := le_add_of_nonneg_right zero_le_one
  obtain ⟨hL,hL',hmin⟩ := walkCutoff_spec n hpos hB
  have hfail := hbound (fun ξ => fromTriple ξ P.triple)
    (fun ξ => walkFamily P.η ξ B₁ G d) (walkCutoff n B₂) hmin hs
    (hsu.trans hM') (hνu.trans hM') hcal
  suffices (walkLaw P θ).real (walkSuccess P θ B₁ B₂ G d (M+1) (1+c))ᶜ ≤
      (C + A * √95) * (n : ℝ)^(-m) by
    rw [measureReal_compl hmeas, probReal_univ] at this
    linarith only [this]
  refine le_trans (measureReal_mono ?_) (hfail ?_)
  · exact fun v hbad hgood => hbad
      (walkSuccess_of_family P θ B₁ B₂ G d (M+1) (1+c) v hgood)
  intro ξ hξ hnear
  have hξ' := hsub ξ hξ
  obtain ⟨hsmall,hgap⟩ := hcomp P.η ξ hη' hξ' hnear
  have hgraph : cg ξ * P.τ^2 ≤ B₂ := by
    have hmin' : min (cg P.η) (cg ξ) * P.τ^2 ≤ B₁ :=
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans
        (P.graph_level.trans_le (hp.trans h₁.le))
    exact (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)).trans
      (cutoff_transfer P.interaction.le hmin' hgap)
  have hf := walkFamily_bounds hδ hξ' hG hgap d
  have hdist := (hlip P ξ hη' hξ' hτ hB' hgraph hsmall).2
  obtain ⟨hmean,hloss⟩ := hw ξ P.τ hξ' hτ hgraph P.b P.support (walkCutoff n B₂) hL hL' hmin
  have hcg := cg_pos hδ hξ'
  exact ⟨fun i => (hf i).1, hdist,
    (hmean _ (fun i => (hf i).2)).enlarge hDM, min 1 (√(B₂/cg ξ)),
    lt_min zero_lt_one (sqrt_pos.mpr (div_pos hpos hcg)), fun i => (hf i).2, hloss⟩

end GraphClustering.Path.Basis
end
