module

public import LocalProfile
public import LocalSeriesBase

/-! The weighted sum over path types is the inner product of two profiles.
The summation includes all lengths and all exterior degrees. -/

@[expose] public section
noncomputable section

namespace GraphClustering.LocalLaw

open GraphClustering.Degree AtomSeries

variable {ℓ : ℕ} {δ R τ₀ B : ℝ} {η : Param ℓ} {e f : Triple ℓ}

private theorem profile_outside (η : Param ℓ) (e : Triple ℓ) (i : Coord)
    (hi : i ∉ Set.range degreeIndex) : profile η e i = 0 := by
  rcases i with k | ⟨j, _ | k, _ | l⟩
  · exact (hi ⟨.inl k, rfl⟩).elim
  · simp [profile, raw, sizeMass]
  · simp [profile, raw, sizeMass]
  · simp [profile, raw, sizeMass]
  · exact (hi ⟨.inr (j,k,l), rfl⟩).elim

variable [NeZero ℓ]

private theorem atomProduct_vertex (hδ : 0 < δ) (hη : InBox δ R η)
    (e f : Triple ℓ) (τ : ℝ) (k : ℕ) :
    atomMass η τ ⟨0,fun _ => k⟩ * weight η e ⟨0,fun _ => k⟩ *
        weight η f ⟨0,fun _ => k⟩ =
      profile η e (.inl k) * profile η f (.inl k) := by
  simp only [atomMass_zero, weight, response, ite_true, profile, raw]
  calc
    _ = Real.sqrt (mass η k) ^ 2 * (avg η e.1 k / rawNorm η e) *
        (avg η f.1 k / rawNorm η f) := by rw [Real.sq_sqrt (mass_pos hδ hη k).le]
    _ = _ := by ring

private theorem atomProduct_path (hδ : 0 < δ) (hη : InBox δ R η)
    (e f : Triple ℓ) (τ : ℝ) (j k l : ℕ) (d : Fin j → ℕ) :
    atomMass η τ ⟨j+1,placeEndpoints k l d⟩ * weight η e ⟨j+1,placeEndpoints k l d⟩ *
        weight η f ⟨j+1,placeEndpoints k l d⟩ =
      profile η e (.inr (j,k+1,l+1)) * profile η f (.inr (j,k+1,l+1)) *
        ∏ i, tilt η (d i) := by
  rw [atomMass_succ hδ hη]
  simp only [placeEndpoints_zero, placeEndpoints_last, placeEndpoints_inner]
  have hs := Real.sq_sqrt (mul_nonneg (mean_pos hδ hη).le
    (pow_nonneg (cg_pos hδ hη).le j))
  have ht := Real.sq_sqrt (mul_nonneg (sizeMass_nonneg hδ hη (k+1))
    (sizeMass_nonneg hδ hη (l+1)))
  rw [mul_assoc (mean η * cg η ^ j), ← hs, ← ht]
  simp only [weight, response, Nat.succ_ne_zero, ite_false, placeEndpoints_zero,
    placeEndpoints_last, profile, raw]
  ring

/-- Absolute convergence holds also for profiles of opposite interaction signs. -/
theorem atomProduct_hasSum (hδ : 0 < δ) (hη : InBox δ R η) (hB : B < 1)
    (he : Admissible η τ₀ B e) (hf : Admissible η τ₀ B f) (τ : ℝ) :
    HasSum (fun a : Atom => atomMass η τ a * weight η e a * weight η f a)
      (∑' i, profile η e i * profile η f i) := by
  refine hasSum_atoms (tilt_hasSum hδ hη) (tilt_nonneg hδ hη)
    (profileProduct_hasSum hδ hη hB he hf).summable.hasSum ?_ ?_
  · intro i hi
    rw [profile_outside η e i hi, zero_mul]
  · rintro ⟨(k | ⟨j, k, l⟩), d⟩
    · change _ = profile η e (.inl k) * profile η f (.inl k) *
        ∏ i : Fin 0, tilt η (d i)
      rw [Fin.prod_univ_zero, mul_one]
      exact atomProduct_vertex hδ hη e f τ k
    · exact atomProduct_path hδ hη e f τ j k l d

/-- The squared normalized weights have total mass one. -/
theorem atomSquare_hasSum (hδ : 0 < δ) (hη : InBox δ R η) (hτ₀ : τ₀ < 1)
    (hB : B < 1) (he : Admissible η τ₀ B e) (τ : ℝ) :
    HasSum (fun a : Atom => atomMass η τ a * weight η e a ^ 2) 1 := by
  have h := atomProduct_hasSum hδ hη hB he he τ
  simp only [mul_assoc, ← sq, (profile_sq_hasSum hδ hη hτ₀ hB he).tsum_eq] at h
  exact h

end GraphClustering.LocalLaw
end
