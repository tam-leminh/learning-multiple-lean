module

public import ProfileDefs
public import ProfileMoments
public import DegreePosterior
public import DegreeRoots

/-! The degree coordinates in the forward Lipschitz estimate of Lemma 19. -/

@[expose] public section
noncomputable section

open Real Finset

namespace GraphClustering.Degree

variable {ℓ : ℕ} {δ R τ B : ℝ} {η η' : Param ℓ} {e : Triple ℓ}

/-- The length-zero contribution to the unnormalized profile. -/
def vertexSeq (η : Param ℓ) (e : Triple ℓ) (k : ℕ) : ℝ :=
  √(mass η k) * avg η e.1 k

/-- The factor of the unnormalized profile associated to either endpoint of a path. -/
def endpointSeq (η : Param ℓ) (e : Triple ℓ) (k : ℕ) : ℝ :=
  √(sizeMass η k) * avg η e.2.1 k

variable [NeZero ℓ]

theorem vertexSeq_bounds (hδ : 0 < δ) (hη : InBox δ R η) (he : Admissible η τ B e) :
    Summable (fun k => vertexSeq η e k ^ 2) ∧ √(∑' k, vertexSeq η e k ^ 2) ≤ 4 := by
  obtain ⟨h, _, hu⟩ := vertexProduct_bounds hδ hη he he
  have hs : HasSum (fun k => vertexSeq η e k ^ 2) (vertexProduct η e e) := by
    apply h.congr_fun
    intro k
    rw [vertexSeq, mul_pow, Real.sq_sqrt (mass_pos hδ hη k).le, sq]
  refine ⟨hs.summable, ?_⟩
  rw [hs.tsum_eq, Real.sqrt_le_iff]
  exact ⟨by norm_num, by norm_num; exact hu⟩

theorem endpointSeq_bounds (hδ : 0 < δ) (hη : InBox δ R η) (he : Admissible η τ B e) :
    Summable (fun k => endpointSeq η e k ^ 2) ∧ √(∑' k, endpointSeq η e k ^ 2) ≤ 2 := by
  obtain ⟨h, _, hu⟩ := endpointProduct_bounds hδ hη he he
  have hs : HasSum (fun k => endpointSeq η e k ^ 2) (endpointProduct η e e) := by
    apply h.congr_fun
    intro k
    rw [endpointSeq, mul_pow, Real.sq_sqrt (sizeMass_nonneg hδ hη k), sq]
  refine ⟨hs.summable, ?_⟩
  rw [hs.tsum_eq, Real.sqrt_le_iff]
  exact ⟨by norm_num, by norm_num; exact hu⟩

private theorem avg_diff (hδ : 0 < δ) (hη' : InBox δ R η')
    {v v' : Fin ℓ → ℝ} {C d : ℝ} (hv : ∀ i, 0 ≤ v i) (hu : ∀ i, v i ≤ 4)
    (hpost : ∀ k i, |posterior η k i - posterior η' k i| ≤ C * d)
    (hd : dist v v' ≤ d) (k : ℕ) :
    |avg η v k - avg η' v' k| ≤ (4 * ℓ * C + 1) * d := by
  unfold avg
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, (C * d * 4 + posterior η' k i * d) := by
      apply sum_le_sum
      intro i _
      have hp := posterior_pos hδ hη' k i
      rw [show posterior η k i * v i - posterior η' k i * v' i =
        (posterior η k i - posterior η' k i) * v i + posterior η' k i * (v i - v' i) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (hv i), abs_of_pos hp, ← Real.dist_eq]
      exact add_le_add (mul_le_mul (hpost k i) (hu i) (hv i) ((abs_nonneg _).trans (hpost k i)))
        (mul_le_mul_of_nonneg_left ((dist_le_pi_dist _ _ i).trans hd) hp.le)
    _ = _ := by
      rw [sum_add_distrib, sum_const, ← sum_mul, posterior_sum hδ hη']
      simp
      ring

private theorem weighted_diff {p p' f f' : ℕ → ℝ} {C A d : ℝ}
    (hd : 0 ≤ d) (hp' : HasSum p' 1) (hn : ∀ k, 0 ≤ p' k)
    (hs : Summable (fun k => (√(p k) - √(p' k)) ^ 2))
    (hl : √(∑' k, (√(p k) - √(p' k)) ^ 2) ≤ C * d)
    (hf : ∀ k, 0 ≤ f k) (hu : ∀ k, f k ≤ 4)
    (ha : ∀ k, |f k - f' k| ≤ A * d) :
    √(∑' k, (√(p k) * f k - √(p' k) * f' k) ^ 2) ≤ √(32 * C ^ 2 + 2 * A ^ 2) * d := by
  have hbound (k : ℕ) : (√(p k) * f k - √(p' k) * f' k) ^ 2 ≤
      32 * (√(p k) - √(p' k)) ^ 2 + 2 * (A * d) ^ 2 * p' k := by
    have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hf k) (hu k) 2)
      (sq_nonneg (√(p k) - √(p' k)))
    have h₂ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) (ha k) 2) (hn k)
    rw [sq_abs] at h₂
    have h₃ : ∀ x y : ℝ, (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by
      intro x y
      linarith only [sq_nonneg (x - y)]
    rw [show √(p k) * f k - √(p' k) * f' k =
      (√(p k) - √(p' k)) * f k + (f k - f' k) * √(p' k) by ring]
    refine (h₃ _ _).trans ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt (hn k)]
    linarith only [h₁, h₂]
  have htotal := (hs.hasSum.mul_left 32).add (hp'.mul_left (2 * (A * d) ^ 2))
  have hs' := Summable.of_nonneg_of_le (fun k => sq_nonneg _) hbound htotal.summable
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, (hasSum_le hbound hs'.hasSum htotal).trans ?_⟩
  rw [mul_pow (Real.sqrt _) d, Real.sq_sqrt (by positivity)]
  linarith only [(Real.sqrt_le_iff.mp hl).2]

/-- Both degree sequences vary Lipschitz continuously in the parameter and the
triple. Only the uniform coordinate bounds on the two conditional moments are needed. -/
theorem endpoint_lipschitz (hδ : 0 < δ) (hR : δ ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ (η η' : Param ℓ) (e e' : Triple ℓ),
      InBox δ R η → InBox δ R η' → Admissible η τ B e → Admissible η' τ B e' →
      √(∑' k, (vertexSeq η e k - vertexSeq η' e' k) ^ 2) ≤ C * dist (η,e) (η',e') ∧
      √(∑' k, (endpointSeq η e k - endpointSeq η' e' k) ^ 2) ≤ C * dist (η,e) (η',e') := by
  obtain ⟨L, hL, roots⟩ := roots_lipschitz (ℓ := ℓ) hδ hR
  obtain ⟨M, hM, post⟩ := posterior_lipschitz (ℓ := ℓ) hδ hR
  refine ⟨√(32 * L ^ 2 + 2 * (4 * ℓ * M + 1) ^ 2), by positivity, ?_⟩
  intro η η' e e' hη hη' he _
  have h₁ : dist η η' ≤ dist (η,e) (η',e') := by
    rw [Prod.dist_eq (x := (η,e))]
    exact le_max_left _ _
  have h₂ : dist e e' ≤ dist (η,e) (η',e') := by
    rw [Prod.dist_eq (x := (η,e))]
    exact le_max_right _ _
  have hq : dist e.1 e'.1 ≤ dist (η,e) (η',e') := by
    rw [Prod.dist_eq] at h₂
    exact (le_max_left _ _).trans h₂
  have hr : dist e.2.1 e'.2.1 ≤ dist (η,e) (η',e') := by
    rw [Prod.dist_eq, Prod.dist_eq (x := e.2)] at h₂
    exact (le_max_left _ _).trans ((le_max_right _ _).trans h₂)
  have hp (k i) := (post η η' hη hη' k i).trans (mul_le_mul_of_nonneg_left h₁ hM.le)
  have hl := (roots η η' hη hη').trans (mul_le_mul_of_nonneg_left h₁ hL.le)
  obtain ⟨hs, hs'⟩ := roots_summable hδ hη hη'
  have hu (i) : e.2.1 i ≤ 4 := (he.r_le i).trans (by norm_num)
  constructor
  · exact weighted_diff dist_nonneg (mass_hasSum hη') (fun k => (mass_pos hδ hη' k).le)
      hs ((le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans hl)
      (avg_nonneg hδ hη he.q_nonneg) (avg_le hδ hη he.q_le)
      (avg_diff hδ hη' he.q_nonneg he.q_le hp hq)
  · exact weighted_diff dist_nonneg (sizeMass_hasSum hδ hη') (sizeMass_nonneg hδ hη')
      hs' ((le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans hl)
      (avg_nonneg hδ hη he.r_nonneg) (avg_le hδ hη hu)
      (avg_diff hδ hη' he.r_nonneg hu hp hr)

end GraphClustering.Degree
end
