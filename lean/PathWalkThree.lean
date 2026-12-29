module
public import PathWalkEstimates

@[expose] public section
noncomputable section
namespace GraphClustering.Path.Walk
open Degree GraphClustering.Path.Basis Finset MeasureTheory Filter
open scoped Classical


variable {ℓ n L K : ℕ} {H D D' B ρ δ R τ : ℝ} {η : Param ℓ}
  {Q : Fin ℓ → Measure ℝ}

theorem Budget.mono (h : Budget η τ B Q n L K H D) (hd : D ≤ D') :
    Budget η τ B Q n L K H D' := by
  intro o a t F ht hf
  obtain ⟨hu,hc⟩ := h ht hf
  exact ⟨hu.trans (mul_le_mul_of_nonneg_right hd (by split <;> positivity)), hc.trans hd⟩

def Three (η : Param ℓ) (τ B : ℝ) (Q : Fin ℓ → Measure ℝ) (n L : ℕ)
    (K : ℕ → ℕ) (H : ℕ → ℝ) (D : ℝ) : Prop :=
  ∀ j ∈ ({1,2,4} : Finset ℕ), Budget η τ B Q n L (K j) (H j) D

theorem three (ℓ : ℕ) [NeZero ℓ] (hδ : 0 < δ) (R : ℝ)
    (hB : 0 < B) (hB' : B < 1) (hρ : 0 < ρ)
    (K : ℕ → ℕ) (H : ℕ → ℝ) (hK : ∀ j, 0 < j → 0 < K j) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ᶠ n : ℕ in atTop, ∀ (η : Param ℓ) (τ : ℝ), InBox δ R η →
    |τ| ≤ 1 - ρ → cg η * τ^2 ≤ B →
    ∀ (Q : Fin ℓ → Measure ℝ) [∀ i, IsProbabilityMeasure (Q i)],
    (∀ i, ∀ᵐ x ∂Q i, x ∈ Set.Icc (0:ℝ) 2) →
    ∀ L : ℕ, (1 < L → 1 < (n:ℝ) * B^(3*(L-1))) → Three η τ B Q n L K H D := by
  have h := estimates ℓ hδ R hB hB' hρ
  obtain ⟨d₁,h₁,b₁⟩ := h _ (hK 1 (by decide)) (H 1)
  obtain ⟨d₂,_,b₂⟩ := h _ (hK 2 (by decide)) (H 2)
  obtain ⟨d₄,_,b₄⟩ := h _ (hK 4 (by decide)) (H 4)
  refine ⟨max d₁ (max d₂ d₄),h₁.trans (le_max_left ..),?_⟩
  unfold Uniform at b₁ b₂ b₄
  filter_upwards [b₁,b₂,b₄] with n h₁ h₂ h₄
  intro η τ hη ht hc Q _ hQ L hL j hj
  simp only [mem_insert,mem_singleton] at hj
  rcases hj with rfl|rfl|rfl
  · exact Budget.mono (h₁ η τ hη ht hc Q hQ L hL) (le_max_left ..)
  · exact Budget.mono (h₂ η τ hη ht hc Q hQ L hL) ((le_max_left ..).trans (le_max_right ..))
  · exact Budget.mono (h₄ η τ hη ht hc Q hQ L hL) ((le_max_right ..).trans (le_max_right ..))

end GraphClustering.Path.Walk
end
