module

public import PathWalkLeadInputs
public import PathWalkLoading

/-! Appendix N, Lean Lemma 18. Uniform approximation of the leading terms of
the open quadratic form and mixed trace in (46) under the comparison law. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
namespace GraphClustering.Path.Walk

open MeasureTheory Filter Real Degree GraphClustering.Path.Basis
open scoped RealInnerProductSpace Topology

variable {ℓ n L : ℕ} {η : Param ℓ} {Q : Fin ℓ → Measure ℝ}
  {δ R B H G τ : ℝ} {e f : Candidate}

variable [NeZero ℓ] [∀ i, IsProbabilityMeasure (Q i)]

/-- The signed quadratic form has one trial vector and one loading vector. -/
theorem leadingOpen_bound (hδ : 0 < δ) (hη : InBox δ R η) (hB : 0 < B) (hB₁ : B < 1)
    (ht : |τ| ≤ 1) (hτ : cg η * τ^2 ≤ B)
    (hQ : ∀ i, ∀ᵐ x ∂Q i, x ∈ Set.Icc (0:ℝ) 2)
    (hn : Endpoint.cap δ R ≤ n) (hL : L+1 ≤ n) (hcut : (n:ℝ)*B^(3*L) ≤ 1)
    (he : Bounded (min 1 (√(B / cg η))) G e) :
    |(∫ v, leadingOpen η (truncate (degreeCutoff n) e) L v ∂comparison n η τ Q) -
      ⟪vector η (fromTriple η (loadingTriple Q τ)), vector η e⟫| ≤
      leadingConstant δ R (max 2 G) B * scale n := by
  have hc := bounded_controlled hδ hη hB.le (le_max_right 2 G) he
  have hm := loading_controlled hδ hη ht hτ (le_max_left 2 G) hQ
  have hn' : 2*R^2/δ ≤ (n:ℝ) := (le_max_left _ _).trans hn
  rw [leadingOpen_integral hδ hη ht hn' hQ, real_inner_comm]
  exact leading_tree_bound hδ hη hB hB₁ hc hm ht hn hL hcut false (fun _ => rfl)

/-- The mixed trace permits different trials, including opposite signs. -/
theorem leadingTrace_bound (hδ : 0 < δ) (hη : InBox δ R η) (hB : 0 < B) (hB₁ : B < 1)
    (ht : |τ| ≤ 1) (hn : Endpoint.cap δ R ≤ n) (hL : L+1 ≤ n) (hcut : (n:ℝ)*B^(3*L) ≤ 1)
    (Q : Fin ℓ → Measure ℝ) [∀ i, IsProbabilityMeasure (Q i)]
    (he : Bounded (min 1 (√(B / cg η))) G e) (hf : Bounded (min 1 (√(B / cg η))) G f) :
    |(∫ v, leadingTrace η (truncate (degreeCutoff n) e) (truncate (degreeCutoff n) f) L v
      ∂comparison n η τ Q) - ⟪vector η e, vector η f⟫| ≤
      leadingConstant δ R (max 2 G) B * scale n := by
  have hc := bounded_controlled hδ hη hB.le (le_max_right 2 G) he
  have hd := bounded_controlled hδ hη hB.le (le_max_right 2 G) hf
  have hn' : 2*R^2/δ ≤ (n:ℝ) := (le_max_left _ _).trans hn
  rw [leadingTrace_integral hδ hη ht hn' Q]
  exact leading_tree_bound hδ hη hB hB₁ hc hd ht hn hL hcut true (by simp)

/-- The two leading means in the parameter window of `WalkMoments`.
The same coefficient works for all sufficiently large n and all laws.
The leading terms themselves allow the full closed interval of interactions. -/
theorem leading_bounds (ℓ : ℕ) [NeZero ℓ] (hδ : 0 < δ) (R G : ℝ)
    (hB : 0 < B) (hB₁ : B < 1) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (η : Param ℓ) (τ : ℝ), InBox δ R η → |τ| ≤ 1 → cg η * τ^2 ≤ B →
      ∀ (Q : Fin ℓ → Measure ℝ) [∀ i, IsProbabilityMeasure (Q i)],
        (∀ i, ∀ᵐ x ∂Q i, x ∈ Set.Icc (0:ℝ) 2) →
      ∀ L : ℕ, 1 ≤ L → (n:ℝ) * B^(3*L) ≤ 1 → (1 < L → 1 < (n:ℝ) * B^(3*(L-1))) →
      (∀ e, Bounded (min 1 (√(B / cg η))) G e →
        |(∫ v, leadingOpen η (truncate (degreeCutoff n) e) L v ∂comparison n η τ Q) -
          ⟪vector η (fromTriple η (loadingTriple Q τ)), vector η e⟫| ≤ c * scale n) ∧
      (∀ e f, Bounded (min 1 (√(B / cg η))) G e → Bounded (min 1 (√(B / cg η))) G f →
        |(∫ v, leadingTrace η (truncate (degreeCutoff n) e) (truncate (degreeCutoff n) f) L v
          ∂comparison n η τ Q) - ⟪vector η e, vector η f⟫| ≤ c * scale n) := by
  refine ⟨leadingConstant δ R (max 2 G) B, leadingConstant_nonneg .., ?_⟩
  filter_upwards [cutoff_fits hB hB₁,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (Endpoint.cap δ R))]
    with n hfit hn
  intro η τ hη ht hτ Q _ hQ L _ hcut hprev
  have hL := hfit L hprev
  exact ⟨fun _ => leadingOpen_bound hδ hη hB hB₁ ht hτ hQ hn hL hcut,
    fun _ _ => leadingTrace_bound hδ hη hB hB₁ ht hn hL hcut Q⟩

end GraphClustering.Path.Walk
end

