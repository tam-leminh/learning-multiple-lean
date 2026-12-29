module

public import Degree
public import ProfileInverseCompact
public import ProfilePositive

/-! Appendix O, Lean Lemma 19. Lipschitz inversion in the full countable profile metric. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section

namespace GraphClustering.Degree

open ProfileRecovery

variable {ℓ : ℕ} {δ R τ τ₀ B : ℝ}

theorem observe_dist_le (η η' : Param ℓ) {f g : Coord → ℝ}
    (hf : Summable fun i => f i ^ 2) (hg : Summable fun i => g i ^ 2) :
    dist (observe η f) (observe η' g) ≤
      max (dist η η') (Real.sqrt (∑' i, (f i - g i) ^ 2)) := by
  have hs : Summable fun i => (f i - g i) ^ 2 :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun i => by
      linarith only [sq_nonneg (f i + g i)]) ((hf.add hg).mul_left 2)
  have hcoord (i : Coord) :
      dist (f i) (g i) ≤ Real.sqrt (∑' j, (f j - g j) ^ 2) := by
    rw [Real.dist_eq, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (hs.le_tsum i (fun _ _ => sq_nonneg _))
  rw [Prod.dist_eq]
  refine max_le_max le_rfl ?_
  rw [Prod.dist_eq]
  refine max_le ((dist_pi_le_iff (Real.sqrt_nonneg _)).mpr fun i => hcoord (.inl i.val)) ?_
  rw [Prod.dist_eq]
  refine max_le ((dist_pi_le_iff (Real.sqrt_nonneg _)).mpr
    fun i => hcoord (.inr (0,i.val+1,i.val+1))) ?_
  rw [Prod.dist_eq]
  exact max_le (hcoord (.inr (0,1,1))) (hcoord (.inr (1,1,1)))

variable [NeZero ℓ]

/-- The inverse estimate in the maximum product metric. Laws and triples
may vary simultaneously, and the two interactions can have opposite signs. -/
theorem profile_inverse_max (hδ : 0 < δ) (R : ℝ) (hτ₀ : 0 < τ₀)
    (hτ : τ < 1) (hB : B < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (η η' : Param ℓ) (e e' : Triple ℓ),
      InBox δ R η → InBox δ R η' → Admissible η τ B e → Admissible η' τ B e' →
      τ₀ ≤ |e.2.2| → τ₀ ≤ |e'.2.2| →
      dist (η,e) (η',e') ≤ C * max (dist η η')
        (Real.sqrt (∑' i, (profile η e i - profile η' e' i) ^ 2)) := by
  obtain ⟨K,hK,h⟩ := uniform_inverse (ℓ := ℓ) hδ hτ₀ (Real.exp_pos (-R)) R τ
    (Real.sqrt (16 + R * 16 / (1 - B)))
  refine ⟨max 1 K, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro η η' e e' hη hη' he he' ht ht'
  have he₁ := mem_domain hη he ht (rawNorm_lower hδ hη hτ hB he) (rawNorm_le hδ hη hτ hB he)
  have he₂ := mem_domain hη' he' ht' (rawNorm_lower hδ hη' hτ hB he')
    (rawNorm_le hδ hη' hτ hB he')
  have hobs := observe_dist_le η η' (profile_sq_hasSum hδ hη hτ hB he).summable
    (profile_sq_hasSum hδ hη' hτ hB he').summable
  rw [Prod.dist_eq]
  apply max_le
  · exact (le_max_left _ _).trans
      (le_mul_of_one_le_left (dist_nonneg.trans (le_max_left _ _)) (le_max_left _ _))
  · exact (h _ he₁ _ he₂).trans (mul_le_mul (le_max_right _ _) hobs dist_nonneg
      (hK.le.trans (le_max_right _ _)))

/-- The inverse estimate with the degree parameter distance and ℓ² error added. -/
theorem profile_inverse_lipschitz (hδ : 0 < δ) (R : ℝ) (hτ₀ : 0 < τ₀)
    (hτ : τ < 1) (hB : B < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (η η' : Param ℓ) (e e' : Triple ℓ),
      InBox δ R η → InBox δ R η' → Admissible η τ B e → Admissible η' τ B e' →
      τ₀ ≤ |e.2.2| → τ₀ ≤ |e'.2.2| →
      dist (η,e) (η',e') ≤ C * (dist η η' +
        Real.sqrt (∑' i, (profile η e i - profile η' e' i) ^ 2)) := by
  obtain ⟨C,hC,h⟩ := profile_inverse_max (ℓ := ℓ) hδ R hτ₀ hτ hB
  refine ⟨C,hC,fun η η' e e' hη hη' he he' ht ht' => ?_⟩
  exact (h η η' e e' hη hη' he he' ht ht').trans (mul_le_mul_of_nonneg_left
    (max_le (le_add_of_nonneg_right (Real.sqrt_nonneg _))
      (le_add_of_nonneg_left dist_nonneg)) hC.le)

end GraphClustering.Degree
end
