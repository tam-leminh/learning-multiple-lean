module

public import PathWalkMoments
public import PathWalkTrue
public import PathWalkFitJoint

/-! Lemma 18, equation (38), in the actual population experiments.
The true degree parameter and the fit on the observed graph are both
covered. The fitted law reuses one vector of posterior indices for every
candidate. All constants in the moment estimates are discharged here. -/

@[expose] public section
noncomputable section
namespace GraphClustering
open MeasureTheory Filter Real Degree LocalLaw PairTest GraphClustering.Path GraphClustering.Path.Basis Matrix
open scoped RealInnerProductSpace

variable {ℓ : ℕ} [NeZero ℓ] {δ R : ℝ}

/-- Equation (38) for the true degree law, uniformly over populations. -/
theorem lemma18_true (hδ : 0 < δ) (hR : δ ≤ R) :
    ∀ B₀ B₁ B₂ ρ G d Λ m : ℝ, 0 ≤ B₀ → B₀ < B₁ → B₁ < B₂ → B₂ < 1 →
      0 < ρ → 0 < G → 0 < d → 0 < m →
    ∃ D c : ℝ, 0 < D ∧ 0 < c ∧
    ∀ᶠ n : ℕ in atTop, ∀ P : Population ℓ, InBox δ R P.η → |P.τ| ≤ 1 - ρ →
      P.B ≤ B₀ → P.ν^2 * P.Phi ≤ Λ →
      let θ := fun _ : Graph n => P.η
      IsProbabilityMeasure (walkLaw P θ) ∧
      MeasurableSet (walkSuccess P θ B₁ B₂ G d D c) ∧
      1 - 95 * (n : ℝ)^(-m) ≤
        (walkLaw P θ).real (walkSuccess P θ B₁ B₂ G d D c) := by
  intro B₀ B₁ B₂ ρ G d Λ m h₀ h₁ h₂ hB hρ hG hd hm
  exact true_walk_bounds hδ hR B₀ B₁ B₂ ρ G d Λ m h₀ h₁ h₂ hB hρ hG hd hm
    (Walk.walk_moments ℓ hδ R G (h₀.trans_lt (h₁.trans h₂)) hB hρ)

/-- Equation (38) at a single measurable fit, with all degree functions,
interactions and pairs of eligible candidates on the same event. -/
theorem lemma18_fitted {S : Set (Param ℓ)} (hδ : 0 < δ) (hR : δ ≤ R)
    (hbox : S.Nonempty) (hsub : ∀ θ ∈ S, InBox δ R θ) :
    ∃ (A : ℕ) (fit : ℕ → (Fin (2 * ℓ) → ℝ) → Param ℓ), 0 < A ∧ FitGrid S A fit ∧
    ∀ B₀ B₁ B₂ ρ G d Λ m : ℝ, 0 ≤ B₀ → B₀ < B₁ → B₁ < B₂ → B₂ < 1 →
      0 < ρ → 0 < G → 0 < d → 0 < m →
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
  obtain ⟨A,fit,hA,hgrid,h⟩ := fitted_walk_bounds hδ hR hbox hsub
  refine ⟨A,fit,hA,hgrid,?_⟩
  intro B₀ B₁ B₂ ρ G d Λ m h₀ h₁ h₂ hB hρ hG hd hm
  exact h B₀ B₁ B₂ ρ G d Λ m h₀ h₁ h₂ hB hρ hG hd hm
    (Walk.walk_moments ℓ hδ R G (h₀.trans_lt (h₁.trans h₂)) hB hρ)

/-- The fit accuracy and all the conclusions of (38) on one event. -/
theorem lemma18_joint {S : Set (Param ℓ)} (hδ : 0 < δ) (hR : δ ≤ R)
    (hbox : S.Nonempty) (hsub : ∀ θ ∈ S, InBox δ R θ) :
    ∃ (A : ℕ) (fit : ℕ → (Fin (2 * ℓ) → ℝ) → Param ℓ), 0 < A ∧ FitGrid S A fit ∧
    ∀ B₀ B₁ B₂ ρ G d Λ m : ℝ, 0 ≤ B₀ → B₀ < B₁ → B₁ < B₂ → B₂ < 1 →
      0 < ρ → 0 < G → 0 < d → 0 < m →
    ∃ C D c : ℝ, 0 < C ∧ 0 < D ∧ 0 < c ∧
    ∀ᶠ n : ℕ in atTop, ∀ P : Population ℓ, P.η ∈ S → |P.τ| ≤ 1 - ρ →
      P.B ≤ B₀ → P.ν^2 * P.Phi ≤ Λ →
      let θ := fun g : Graph n => fit n (histogram ℓ g)
      IsProbabilityMeasure (walkLaw P θ) ∧
      MeasurableSet (walkJointSuccess P θ B₁ B₂ G d D c C) ∧
      1 - (2*C + A * √95) * (n : ℝ)^(-m) ≤
        (walkLaw P θ).real (walkJointSuccess P θ B₁ B₂ G d D c C) := by
  obtain ⟨A,fit,hA,hgrid,h⟩ := fitted_walk_joint hδ hR hbox hsub
  refine ⟨A,fit,hA,hgrid,?_⟩
  intro B₀ B₁ B₂ ρ G d Λ m h₀ h₁ h₂ hB hρ hG hd hm
  exact h B₀ B₁ B₂ ρ G d Λ m h₀ h₁ h₂ hB hρ hG hd hm
    (Walk.walk_moments ℓ hδ R G (h₀.trans_lt (h₁.trans h₂)) hB hρ)

omit [NeZero ℓ] in
/-- The four estimates in (38) for any two eligible candidates chosen
on the event, with the constants exhibited. The normalization is positive. -/
theorem lemma18_bounds {n : ℕ} {P : Population ℓ} {θ : Graph n → Param ℓ}
    {B₁ B₂ G d D c : ℝ} {v : Vertex n ℓ} {e f : Candidate}
    (hv : v ∈ walkSuccess P θ B₁ B₂ G d D c)
    (he : Eligible P.η (θ v.1.2.1) B₁ G d e)
    (hf : Eligible P.η (θ v.1.2.1) B₁ G d f) :
    let ξ := θ v.1.2.1
    let K := fun a => Path.raw (fromGraph ξ v.1.2.1 v.1.2.2) (walkCutoff n B₂) a
    let H := fun a => normalized (K a)
    let X := vertexSignal v.1.1 v.2
    let T := profile (vector P.η (fromTriple P.η P.triple))
    let F := fun a => profile (vector ξ a)
    let r := c * scale n
    let d' := min d (G/2)
    0 < Z (K e) ∧ |Z (K e) - ‖vector ξ e‖ ^ 2| ≤ r ∧
    |P.ν * form (H e) X - √(P.ν^2 * P.Phi) * ⟪T, F e⟫| ≤ signalFactor D d' * r ∧
    |innerTrace (H e) (H f) - ⟪F e, F f⟫| ≤ traceFactor d' * r ∧
    length (H e *ᵥ X) + length ((H e)^2 *ᵥ X) + ((H e)^4).trace / n ≤ momentCap D d' := by
  let I := {a // Eligible P.η (θ v.1.2.1) B₁ G d a}
  let i : I := ⟨e, he⟩
  let j : I := ⟨f, hf⟩
  have h := hv
  simp only [walkSuccess,Set.mem_ofPred_eq,mixedEvent] at h
  exact ⟨h.positive i,h.z i,h.openForm i,h.mixed i j,h.moments i⟩

end GraphClustering
end
