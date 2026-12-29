module

public import PathWalkLoadingKernel
public import PathWalkTreeSeg

/-! Conditional endpoint moments with possibly atomic loading measures.
No normalization on the population mean of the loadings is required. -/

@[expose] public section
noncomputable section
namespace GraphClustering.Path.Walk
open Finset MeasureTheory Degree PairTest
open scoped Classical

variable {ℓ n L : ℕ} {η : Param ℓ} {δ R τ : ℝ}
  {Q : Fin ℓ → Measure ℝ} [∀ i, IsProbabilityMeasure (Q i)]

private def rootFactor (i j k : Fin n) (t : ℝ) : ℝ :=
  (if k = i then Real.sqrt t else 1) * (if k = j then Real.sqrt t else 1)

private theorem root_integral (Q : Fin ℓ → Measure ℝ) [∀ i, IsProbabilityMeasure (Q i)]
    (x : Fin n → Label ℓ) (h : Fin n → Fin ℓ) (i j : Fin n) :
    (∫ b, Real.sqrt (b i) * Real.sqrt (b j) ∂loadingLaw Q (swapLabels x h)) =
      ∏ k, ∫ t, rootFactor i j k t ∂Q (h k) := by
  have hp (b : Fin n → ℝ) : Real.sqrt (b i) * Real.sqrt (b j) = ∏ k, rootFactor i j k (b k) := by
    simp only [rootFactor, prod_mul_distrib, prod_ite_eq', mem_univ, ite_true]
  simp_rw [hp, loadingLaw, swapLabels]
  rw [integral_fintype_prod_eq_prod (E := fun _ => ℝ) (rootFactor i j)]

private theorem start_eq_stop (s : Seg n L) : start s = stop s ↔ s.1.val = 0 := by
  rw [start, stop, EmbeddingLike.apply_eq_iff_eq]
  exact ⟨fun h => by simpa using congrArg Fin.val h.symm, fun h => Fin.ext (by simpa using h.symm)⟩

theorem posterior_roots [NeZero ℓ] (hδ : 0 < δ) (hη : InBox δ R η)
    (hQ : ∀ i, ∀ᵐ t ∂Q i, t ∈ Set.Icc (0:ℝ) 2)
    (τ : ℝ) (x : Fin n → Label ℓ) (g : Graph n) (s : Seg n L) :
    (∑ h : Fin n → Fin ℓ, (∏ k, posterior η (Degree.degree g k) (h k)) *
      ∫ b, Real.sqrt (b (start s)) * Real.sqrt (b (stop s)) ∂loadingLaw Q (swapLabels x h)) =
    coeff (Degree.degree g) (fromTriple η (Basis.loadingTriple Q τ)) s := by
  let w (k : Fin n) (a : Fin ℓ) := posterior η (Degree.degree g k) a *
    ∫ t, rootFactor (start s) (stop s) k t ∂Q a
  simp only [root_integral, ← prod_mul_distrib]
  change (∑ h : Fin n → Fin ℓ, ∏ k, w k (h k)) = _
  rw [← Fintype.prod_sum (κ := fun _ => Fin ℓ) w, coeff]
  by_cases hs : s.1.val = 0
  · have he := (start_eq_stop s).mpr hs
    rw [ite_eq_left hs, prod_eq_single (start s)]
    · unfold fromTriple Basis.loadingTriple Degree.avg
      refine sum_congr rfl fun a _ => congrArg (_ * ·) (integral_congr_ae ?_)
      filter_upwards [hQ a] with t ht
      simp [rootFactor, he, Real.mul_self_sqrt ht.1]
    · intro k _ hk
      simp [w, rootFactor, ← he, hk, posterior_sum hδ hη]
    · simp
  · have he : start s ≠ stop s := mt (start_eq_stop s).mp hs
    let f := fromTriple η (Basis.loadingTriple Q τ)
    have hw (k : Fin n) : ∑ a, w k a =
        (if k = start s then f.h (Degree.degree g k) else 1) *
        (if k = stop s then f.h (Degree.degree g k) else 1) := by
      by_cases hi : k = start s
      · subst k
        simp [w, rootFactor, he, f, fromTriple, Degree.avg, Basis.loadingTriple]
      · by_cases hj : k = stop s <;>
          simp [w, rootFactor, hi, hj, he.symm, f, fromTriple, Degree.avg, Basis.loadingTriple,
            posterior_sum hδ hη]
    rw [ite_eq_right hs]
    simp only [hw, f, prod_mul_distrib, prod_ite_eq', mem_univ, ite_true]

end GraphClustering.Path.Walk
end
