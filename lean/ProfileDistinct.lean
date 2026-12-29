module

public import ProfilePositive

/-! Appendix E, Case 2. Recovering the covariance from the coordinates at
path length zero yields strict separation at a common degree law. -/

@[expose] public section
noncomputable section

namespace GraphClustering.Degree

variable {ℓ : ℕ} {δ R τ B : ℝ} {η : Param ℓ} {e e' : Triple ℓ}

/-- The finite covariance formula in Section 2.3 with rates yᵢ = D a⁽ⁱ⁾. -/
def covariance (η : Param ℓ) (e : Triple ℓ) : ℝ :=
  (∑ i, η.1 i * η.2 i * e.1 i) / mean η - 1

variable [NeZero ℓ]

/-- At the population law, E[K q(K)] equals the numerator in the covariance. -/
theorem degree_q_hasSum (hδ : 0 < δ) (hη : InBox δ R η) (e : Triple ℓ) :
    HasSum (fun k : ℕ => (k : ℝ) * (mass η k * avg η e.1 k))
      (∑ i, η.1 i * η.2 i * e.1 i) := by
  have h := hasSum_sum (s := Finset.univ) (fun i _ =>
    ((phi_first_hasSum (η.2 i)).mul_left (η.1 i)).mul_right (e.1 i))
  refine h.congr_fun fun k => ?_
  rw [mass_mul_avg hδ hη, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The first identity following (8) recovers the inverse normalization. -/
theorem profile_vertex_scale (hδ : 0 < δ) (hη : InBox δ R η)
    (he : Admissible η τ B e) :
    HasSum (fun k => Real.sqrt (mass η k) * profile η e (.inl k))
      (1 / rawNorm η e) := by
  have h := hasSum_sum (s := Finset.univ) (fun i _ =>
    ((phi_hasSum (η.2 i)).mul_left (η.1 i)).mul_right (e.1 i))
  simp only [mul_one, he.total] at h
  refine (h.div_const (rawNorm η e)).congr_fun fun k => ?_
  rw [profile, raw, ← mul_div_assoc, ← mul_assoc, Real.mul_self_sqrt (mass_pos hδ hη k).le,
    mass_mul_avg hδ hη]

/-- The degree-weighted sum of the same coordinates recovers D(1+C)
once the normalization has been recovered. -/
theorem profile_vertex_first (hδ : 0 < δ) (hη : InBox δ R η) (e : Triple ℓ) :
    HasSum (fun k : ℕ => (k : ℝ) * (Real.sqrt (mass η k) * profile η e (.inl k)))
      ((∑ i, η.1 i * η.2 i * e.1 i) / rawNorm η e) := by
  refine ((degree_q_hasSum hδ hη e).div_const (rawNorm η e)).congr_fun fun k => ?_
  rw [profile, raw, ← mul_div_assoc, ← mul_assoc, Real.mul_self_sqrt (mass_pos hδ hη k).le,
    ← mul_div_assoc]

theorem profile_vertex_ne_of_covariance_ne (hδ : 0 < δ) (hη : InBox δ R η)
    (hτ : τ < 1) (hB : B < 1) (he : Admissible η τ B e) (he' : Admissible η τ B e')
    (hneq : covariance η e ≠ covariance η e') :
    ∃ k, profile η e (.inl k) ≠ profile η e' (.inl k) := by
  by_contra! heq
  have hz := (profile_vertex_scale hδ hη he).unique
    ((profile_vertex_scale hδ hη he').congr_fun fun k => by rw [heq k])
  have hz' : rawNorm η e = rawNorm η e' := by simpa only [one_div, inv_inj] using hz
  have hf := (profile_vertex_first hδ hη e).unique
    ((profile_vertex_first hδ hη e').congr_fun fun k => by rw [heq k])
  rw [← hz', div_left_inj₀ (rawNorm_pos hδ hη hτ hB he).ne'] at hf
  exact hneq (by unfold covariance; rw [hf])

/-- Distinct covariances at a common degree law imply an inner product
strictly between zero and one, as needed for the test in Proposition 3. -/
theorem profile_overlap_strict (hδ : 0 < δ) (hη : InBox δ R η)
    (hτ : τ < 1) (hB : B < 1) (he : Admissible η τ B e) (he' : Admissible η τ B e')
    (hneq : covariance η e ≠ covariance η e') :
    0 < (∑' i, profile η e i * profile η e' i) ∧
      (∑' i, profile η e i * profile η e' i) < 1 := by
  constructor
  · have hR := (hδ.trans_le (hη.rate 0)).le.trans (hη.rate_le 0)
    obtain ⟨c, hc, h⟩ := profile_uniform_positive (ℓ := ℓ) hδ hR
      ((abs_nonneg _).trans he.abs_le) hτ hB
    exact hc.trans_le (h η hη e e' he he')
  obtain ⟨k, hk⟩ := profile_vertex_ne_of_covariance_ne hδ hη hτ hB he he' hneq
  have hm := profileProduct_hasSum hδ hη hB he he'
  have hs : HasSum (fun i => (profile η e i - profile η e' i) ^ 2)
      (1 + 1 - 2 * (∑' i, profile η e i * profile η e' i)) := by
    have ht := ((profile_sq_hasSum hδ hη hτ hB he).add
      (profile_sq_hasSum hδ hη hτ hB he')).sub (hm.summable.hasSum.mul_left 2)
    exact ht.congr_fun fun i => by ring
  have hpos := (sq_pos_of_ne_zero (sub_ne_zero.mpr hk)).trans_le
    (hs.summable.le_tsum (.inl k) (fun _ _ => sq_nonneg _))
  rw [hs.tsum_eq] at hpos
  linarith only [hpos]

end GraphClustering.Degree
end
