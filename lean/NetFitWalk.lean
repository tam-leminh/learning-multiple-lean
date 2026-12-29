module

public import NetFitTransfer
public import PathWalkFitJoint

/-! Joint fit and path estimates when the truth lies in a smaller set.
Change of law is applied directly to failure of the joint event. On
nearby grid points the parameter error is already controlled, so
one tail term suffices for both claims. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset Filter
namespace GraphClustering.NetFit

open MeasureTheory Real Degree LocalLaw PairTest GraphClustering.Path GraphClustering.Path.Basis

variable {ℓ : ℕ} {δ R B₁ B₂ : ℝ}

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

theorem joint_of_fit {truth : Param ℓ → Prop} {A : ℕ}
    {est : ℕ → (Fin (2*ℓ) → ℝ) → Param ℓ}
    (hδ : 0 < δ) (hR : δ ≤ R) (hsub : ∀ η, truth η → InBox δ R η)
    (hgrid : FitGrid {ξ | InBox δ R ξ} A est)
    (hfit : ∀ M : ℝ, 0 < M → ∃ C : ℝ, 0 < C ∧
      ∀ᶠ n : ℕ in atTop, ∀ (η : Param ℓ) (τ : ℝ), truth η → |τ| ≤ 1 →
      graphAvg (n := n) η τ (fun g =>
        if C * √(log n / n) < paramDistance (est n (histogram ℓ g)) η
        then 1 else 0) ≤ C * (n : ℝ)^(-M)) :
    ∀ B₀ B₁ B₂ ρ G d Λ m : ℝ, 0 ≤ B₀ → B₀ < B₁ → B₁ < B₂ → B₂ < 1 →
      0 < ρ → 0 < G → 0 < d → 0 < m → WalkMoments ℓ δ R B₂ G ρ →
    ∃ C D c : ℝ, 0 < C ∧ 0 < D ∧ 0 < c ∧
    ∀ᶠ n : ℕ in atTop, ∀ P : Population ℓ, truth P.η → |P.τ| ≤ 1 - ρ →
      P.B ≤ B₀ → P.ν^2 * P.Phi ≤ Λ →
      let θ := fun g : Graph n => est n (histogram ℓ g)
      IsProbabilityMeasure (walkLaw P θ) ∧
      MeasurableSet (walkJointSuccess P θ B₁ B₂ G d D c C) ∧
      1 - (C + A * √95) * (n : ℝ)^(-m) ≤
        (walkLaw P θ).real (walkJointSuccess P θ B₁ B₂ G d D c C) := by
  intro B₀ B₁ B₂ ρ G d Λ m h₀ h₁ h₂ hB hρ hG hd hm hmom
  have hpos : 0 < B₂ := h₀.trans_lt (h₁.trans h₂)
  have ht : 1 - ρ < 1 := sub_lt_self _ hρ
  obtain ⟨C,H,hC,hH,htr⟩ := transfer hδ hR hsub hgrid hfit (1-ρ) m ht hm
  obtain ⟨b,hb,hu⟩ := uniform_raw_sampler (ι := Candidate) (ℓ := ℓ) hδ hR hH
  obtain ⟨D,c,W,hD,hc,hW,hwalk⟩ := hmom b hb
  obtain ⟨K,hK,hlip⟩ := generating_transport ℓ hδ hR ht hB
  obtain ⟨J,hJ,hcut⟩ := cutoff_growth hpos hB
  let M := max D (max (√(16 + R * 16 / (1-B₂))) (√Λ / exp (-R)))
  have hDM : D ≤ M := le_max_left _ _
  have hM := hD.trans hDM
  have hd' : 0 < min d (G/2) := lt_min hd (half_pos hG)
  refine ⟨C,M+1,1+c,hC,by positivity,by positivity,?_⟩
  filter_upwards [htr, hu W G J hW hJ, hwalk, fit_comparisons ℓ hδ R C h₂,
    fit_eventually hd' (show 0 < 1+c by positivity) (K*C),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (2*R^2/δ)),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (4*R^2/δ)),
    eventually_gt_atTop 0] with n hmain hr hw hcomp hsmall hn' hn'' hn₀
  intro P hη hτ hp hΛ θ
  have hη' := hsub P.η hη
  have hθ (g : Graph n) : InBox δ R (θ g) := hgrid.mem hn₀ _
  have hprob := walkLaw_prob hδ hη' hθ hn''
  have hmeas := walkJointSuccess_measurable P θ B₁ B₂ G d (M+1) (1+c) C
  refine ⟨hprob,hmeas,?_⟩
  suffices (walkLaw P θ).real (walkJointSuccess P θ B₁ B₂ G d (M+1) (1+c) C)ᶜ ≤
      (C + A * √95) * (n : ℝ)^(-m) by
    rw [measureReal_compl hmeas, probReal_univ] at this
    linarith only [this]
  rw [walkLaw_real hδ hη' hθ hn'' hmeas.compl]
  apply hmain P.τ hτ P.η hη
    (fun ξ => Path.failure P.b
      (fun v => v ∈ walkJointSuccess P (fun _ => ξ) B₁ B₂ G d (M+1) (1+c) C))
    (fun _ _ => failure_bounds P.b _)
  intro ξ hξ hnear
  have hB' := hp.trans (h₁.trans h₂).le
  obtain ⟨hs,hsd,hν,hcal⟩ := generating_calibration P hδ hη' ht hτ hB hB' hΛ
  have hsu : ‖vector P.η (fromTriple P.η P.triple)‖ ≤ M :=
    hsd.trans ((le_max_left _ _).trans (le_max_right _ _))
  have hνu : P.ν ≤ M := hν.trans ((le_max_right _ _).trans (le_max_right _ _))
  have hM' : M ≤ M+1 := le_add_of_nonneg_right zero_le_one
  obtain ⟨hL,hL',hmin⟩ := walkCutoff_spec n hpos hB
  obtain ⟨hclose,hgap⟩ := hcomp P.η ξ hη' hξ hnear
  have hgraph : cg ξ * P.τ^2 ≤ B₂ := by
    have hmin' : min (cg P.η) (cg ξ) * P.τ^2 ≤ B₁ :=
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans
        (P.graph_level.trans_le (hp.trans h₁.le))
    exact (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)).trans
      (cutoff_transfer P.interaction.le hmin' hgap)
  have hf := walkFamily_bounds hδ hξ hG hgap d
  have hdist := (hlip P ξ hη' hξ hτ hB' hgraph hclose).2
  obtain ⟨hmean,hloss⟩ := hw ξ P.τ hξ hτ hgraph P.b P.support (walkCutoff n B₂) hL hL' hmin
  have ht₀ := lt_min zero_lt_one (sqrt_pos.mpr (div_pos hpos (cg_pos hδ hξ)))
  have hraw := hr ξ P.τ hξ P.interaction.le P.b (walkCutoff n B₂) _
    (hcut n _ hn₀ hmin) ht₀ hloss (fromTriple ξ P.triple) (walkFamily P.η ξ B₁ G d)
    M c hM (fun i => (hf i).2) ((hmean _ (fun i => (hf i).2)).enlarge hDM)
  rw [raw_failure_real hδ hξ P.interaction.le hn'] at hraw
  refine le_trans ?_ hraw
  apply Expect_mono (jointMass_nonneg hδ hξ P.interaction.le hn')
  intro x g j
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro a hbad hgood
  refine hbad ⟨walkSuccess_of_family P (fun _ => ξ) B₁ B₂ G d (M+1) (1+c) _ ?_, hnear⟩
  have hdiff := hdist.trans (mul_le_mul_of_nonneg_left hnear hK)
  rw [← mul_assoc] at hdiff
  exact raw_to_mixed hd' (mul_nonneg (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    hsmall.2 (fun i => (hf i).1) hs (hsu.trans hM') P.strength.le (hνu.trans hM')
    hcal (hdiff.trans hsmall.1) hgood

end GraphClustering.NetFit
end
