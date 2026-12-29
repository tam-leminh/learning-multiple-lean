module

public import PathApproxEvent
public import NetFitJoint

/-! The randomized algorithm following Lemma 18, for both choices of degree parameter. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real Matrix
open GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.PairTest
open GraphClustering.Path GraphClustering.Path.Basis GraphClustering.Replicate
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Path.Approx

variable {ℓ : ℕ} [NeZero ℓ] {δ R B₀ B₁ B₂ ρ G d M : ℝ}

/-- At the true parameter, evaluate the whole path matrix in polynomially
many operations from the centered entries, interaction and fair bits.
All four estimates hold simultaneously with failure probability ≤ 97 n⁻ᴹ. -/
theorem lemma18_algorithm_true (hδ : 0 < δ) (hR : δ ≤ R)
    (h₀ : 0 ≤ B₀) (h₁ : B₀ < B₁) (h₂ : B₁ < B₂) (hB : B₂ < 1)
    (hρ : 0 < ρ) (hG : 0 < G) (hd : 0 < d) (hM : 0 < M) (Λ : ℝ) :
    ∃ (k p : ℕ) (D c : ℝ), 0 < D ∧ 0 < c ∧
    ∀ᶠ n : ℕ in atTop, Color.BitProgram n (walkCutoff n B₂) k p ∧
    ∀ P : Population ℓ, InBox δ R P.η → |P.τ| ≤ 1 - ρ → P.B ≤ B₀ → P.ν^2 * P.Phi ≤ Λ →
      Guarantee k P (fun _ : Graph n => P.η) B₁ B₂ G d D c M 97 := by
  obtain ⟨D,c,hD,hc,hw⟩ := lemma18_true (ℓ := ℓ) hδ hR B₀ B₁ B₂ ρ G d Λ M
    h₀ h₁ h₂ hB hρ hG hd hM
  obtain ⟨k,p,hbit⟩ := transfer (ℓ := ℓ) hδ hR h₀ h₁ h₂ hB hG hd Λ M 0 D c 95
  refine ⟨k,p,D,c,hD,hc,?_⟩
  filter_upwards [hw,hbit] with n h hb
  refine ⟨hb.1,?_⟩
  intro P hP hτ hB' hΛ
  obtain ⟨hp,hm,hprob⟩ := h P hP hτ hB' hΛ
  rw [show (97:ℝ) = 95 + 2 by norm_num]
  refine hb.2 P _ _ hP hB' hΛ (fun _ => hP) hp hm hprob ?_
  intro v hv
  exact ⟨hv, by simp [paramDistance]⟩

/-- For the explicit histogram estimator, including the common posterior
draws, the same path algorithm attains the four estimates. -/
theorem lemma18_algorithm_fitted (hδ : 0 < δ) (hR : δ ≤ R)
    (h₀ : 0 ≤ B₀) (h₁ : B₀ < B₁) (h₂ : B₁ < B₂) (hB : B₂ < 1)
    (hρ : 0 < ρ) (hG : 0 < G) (hd : 0 < d) (hM : 0 < M) (Λ : ℝ)
    (hbox : {η : Param ℓ | InBox δ R η}.Nonempty) :
    ∃ (k p : ℕ) (D c F : ℝ), 0 < D ∧ 0 < c ∧ 0 < F ∧
    ∀ᶠ n : ℕ in atTop, Color.BitProgram n (walkCutoff n B₂) k p ∧
    ∀ P : Population ℓ, InBox δ R P.η → |P.τ| ≤ 1 - ρ → P.B ≤ B₀ → P.ν^2 * P.Phi ≤ Λ →
      let θ := fun g : Graph n => NetFit.fit δ R n (histogram ℓ g)
      Guarantee k P θ B₁ B₂ G d D c M F := by
  obtain ⟨A,hA,hgrid,hfit⟩ := NetFit.fit_joint hδ hR hbox
  obtain ⟨C,D,c,hC,hD,hc,hw⟩ := hfit B₀ B₁ B₂ ρ G d Λ M h₀ h₁ h₂ hB hρ hG hd hM
  have hδ' : 0 < δ/2 := by positivity
  have hR' : δ/2 ≤ R+1 := by linarith
  obtain ⟨k,p,hbit⟩ := transfer (ℓ := ℓ) hδ' hR' h₀ h₁ h₂ hB hG hd Λ M C D c (2*C + A*√95)
  refine ⟨k,p,D,c,2*C + A*√95 + 2,hD,hc,by positivity,?_⟩
  filter_upwards [hw,hbit,eventually_gt_atTop 0] with n h hb hn
  refine ⟨hb.1,?_⟩
  intro P hP hτ hB' hΛ θ
  obtain ⟨hp,hm,hprob⟩ := h P hP hτ hB' hΛ
  exact hb.2 P θ _ (NetFit.enlarge hδ hP) hB' hΛ (fun g => hgrid.mem hn (histogram ℓ g))
    hp hm hprob Set.Subset.rfl

/-- The grid version of Lemma 18. One fit on an arbitrary nonempty
admissible set works before the constants and tail exponent are chosen. -/
theorem lemma18_algorithm_grid {S : Set (Param ℓ)} (hδ : 0 < δ) (hR : δ ≤ R)
    (hbox : S.Nonempty) (hsub : ∀ θ ∈ S, InBox δ R θ) :
    ∃ (A : ℕ) (fit : ℕ → (Fin (2 * ℓ) → ℝ) → Param ℓ), 0 < A ∧ FitGrid S A fit ∧
    ∀ B₀ B₁ B₂ ρ G d Λ M : ℝ, 0 ≤ B₀ → B₀ < B₁ → B₁ < B₂ → B₂ < 1 →
      0 < ρ → 0 < G → 0 < d → 0 < M →
    ∃ (k p : ℕ) (D c F : ℝ), 0 < D ∧ 0 < c ∧ 0 < F ∧
    ∀ᶠ n : ℕ in atTop, Color.BitProgram n (walkCutoff n B₂) k p ∧
    ∀ P : Population ℓ, P.η ∈ S → |P.τ| ≤ 1 - ρ → P.B ≤ B₀ → P.ν^2 * P.Phi ≤ Λ →
      let θ := fun g : Graph n => fit n (histogram ℓ g)
      Guarantee k P θ B₁ B₂ G d D c M F := by
  obtain ⟨A,fit,hA,hgrid,hfit⟩ := lemma18_joint hδ hR hbox hsub
  refine ⟨A,fit,hA,hgrid,?_⟩
  intro B₀ B₁ B₂ ρ G d Λ M h₀ h₁ h₂ hB hρ hG hd hM
  obtain ⟨C,D,c,hC,hD,hc,hw⟩ := hfit B₀ B₁ B₂ ρ G d Λ M h₀ h₁ h₂ hB hρ hG hd hM
  obtain ⟨k,p,hbit⟩ := transfer (ℓ := ℓ) hδ hR h₀ h₁ h₂ hB hG hd Λ M C D c (2*C + A*√95)
  refine ⟨k,p,D,c,2*C + A*√95 + 2,hD,hc,by positivity,?_⟩
  filter_upwards [hw,hbit,eventually_gt_atTop 0] with n h hb hn
  refine ⟨hb.1,?_⟩
  intro P hP hτ hB' hΛ θ
  obtain ⟨hp,hm,hprob⟩ := h P hP hτ hB' hΛ
  exact hb.2 P θ _ (hsub _ hP) hB' hΛ (fun g => hsub _ (hgrid.mem hn (histogram ℓ g)))
    hp hm hprob Set.Subset.rfl

end GraphClustering.Path.Approx
end
