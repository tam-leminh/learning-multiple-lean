module

public import LikelihoodOriginalUniform

/-! Original pressure argument for the angular likelihood. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.PairTest GraphClustering.Reference GraphClustering.Probe GraphClustering.Angular
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Likelihood.Original

variable {n p ℓ : ℕ} {δ T K H b y : ℝ} {P Q : Population ℓ}
variable {w v : E p} {g : Graph n} {a : Aux n ℓ} {x j : Fin n → Label ℓ} {z t : Fin n → ℝ}
variable {U V : Set (Vertex n ℓ)}
variable {F : Test n p ℓ} {c : ℝ≥0∞}



variable {ε B₁ B₂ G d : ℝ}

/-- Original restriction and pressure calculation for a single law. -/
theorem lemma25_recovery (hd : 0 < δ) (ht : 0 < T) (hb : 1 ≤ b) (he : 0 < ε) (he' : ε < 1) :
    0 < δ/4 ∧ ∃ J C : ℝ, 0 < J ∧ 0 < C ∧
    ∀ᶠ n : ℕ in atTop, ∀ p, Side n p b → ∀ ℓ, ∀ [NeZero ℓ], ∀ P : Population ℓ,
    ∀ h : Range P δ T,
      let U := originalChosen P δ T ε J (Set.univ : Set (Vertex n ℓ))
      Guarantee h Set.univ U ε C p ∧ Comparison P P U U (radius ε) C (δ/4) p := by
  obtain ⟨J,C,hj,hc,hu⟩ := uniform hd ht hb he he'
  refine ⟨by positivity,J,C,hj,hc,?_⟩
  filter_upwards [hu] with n hn
  intro p hp ℓ _ P h U
  obtain ⟨hg,hm⟩ := hn p hp ℓ
  exact ⟨hg P h _ MeasurableSet.univ (by simp),
    hm P P h.self _ _ MeasurableSet.univ (by simp) MeasurableSet.univ (by simp)⟩

/-- The same law-specific restrictions work for all partners and further tests.
The coefficient δ/4 is independent of ε. -/
theorem lemma25 [NeZero ℓ] {δ₀ B₀ : ℝ} (hd : 0 < δ) (hs : 0 ≤ B₀)
    (h₀ : 0 < δ₀) (hT : δ₀ ≤ T) (hb : 1 ≤ b)
    (h₁ : B₀ < B₁) (h₂ : B₁ < B₂) (h₃ : B₂ < 1) (hG : 0 < G) (hd' : 0 < d) :
    0 < δ/4 ∧ ∃ D c₀, 0 < D ∧ 0 < c₀ ∧ ∀ ε : ℝ, 0 < ε → ε < 1 →
    ∃ J C : ℝ, 0 < J ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ p, Side n p b →
      let A := fun P : Population ℓ => mixed P n B₁ B₂ G d D c₀
      let U := fun P => originalChosen P δ T ε J (A P)
      (∀ P : Population ℓ, ∀ h : Range P δ T, P.B ≤ B₀ → InBox δ₀ T P.η →
        Guarantee h (A P) (U P) ε C p) ∧
      (∀ P Q : Population ℓ, Partners P Q δ T → P.B ≤ B₀ → Q.B ≤ B₀ → InBox δ₀ T P.η →
        Comparison P Q (U P) (U Q) (radius ε) C (δ/4) p) := by
  obtain ⟨D,c₀,hD,hc,hu⟩ := mixed_at (ℓ := ℓ) hd hs h₀ hT h₁ h₂ h₃ hG hd'
  have ht := h₀.trans_le hT
  refine ⟨by positivity,D,c₀,hD,hc,?_⟩
  intro ε he he'
  obtain ⟨J,C,hj,hc',hf⟩ := uniform hd ht hb he he'
  refine ⟨J,C,hj,hc',?_⟩
  filter_upwards [hu (ε/2) (by positivity),hf] with n hm hn
  intro p hp A U
  obtain ⟨hg,hr⟩ := hn p hp ℓ
  rw [show ε/2/3 = ε/6 by ring] at hm
  refine ⟨fun P h hB hP => hg P h _ (hm P h hB hP).1 (hm P h hB hP).2,?_⟩
  intro P Q h hB hC hP
  have h₄ := hm P h.left hB hP
  have h₅ := hm Q h.right hC (h.same.symm ▸ hP)
  exact hr P Q h _ _ h₄.1 h₄.2 h₅.1 h₅.2

end GraphClustering.Likelihood.Original
end
