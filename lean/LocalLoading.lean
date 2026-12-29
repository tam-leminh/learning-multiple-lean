module

public import LocalLoadingBound
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section
noncomputable section
open Finset MeasureTheory GraphClustering.Degree GraphClustering.PairTest
open scoped Classical

namespace GraphClustering.LocalLaw

variable {ℓ n : ℕ}

variable {η : Param ℓ} {e : Triple ℓ} {b : Fin ℓ → Measure ℝ} {δ R τ B : ℝ}

/-- Conditional integration under the finite mixture, eliminating the
posterior draw whenever the loading expectation is independent of it. -/
theorem integral_vertexLaw_eq_jointAvg [NeZero ℓ] (hδ : 0 < δ) (hη : InBox δ R η)
    (ht : |τ| ≤ 1) (hn : 2*R^2/δ ≤ n)
    {F : Vertex n ℓ → ℝ} {G : (Fin n → Label ℓ) → Graph n → ℝ}
    (hm : Measurable F) (hi : Integrable F (vertexLaw n η τ b))
    (hc : ∀ x g h, (∫ t, F ((x,g,h), t) ∂loadingLaw b x) = G x g) :
    (∫ v, F v ∂vertexLaw n η τ b) = jointAvg η τ G := by
  rw [← Path.Expect_joint hδ hη, Path.Expect, vertexLaw]
  unfold vertexLaw at hi
  rw [integral_finsetSum_measure (integrable_finsetSum_measure.mp hi)]
  refine sum_congr rfl fun x hx => ?_
  have hi' := integrable_finsetSum_measure.mp hi x hx
  rw [integral_finsetSum_measure (integrable_finsetSum_measure.mp hi')]
  refine sum_congr rfl fun g hg => ?_
  have hi'' := integrable_finsetSum_measure.mp hi' g hg
  rw [integral_finsetSum_measure (integrable_finsetSum_measure.mp hi'')]
  refine sum_congr rfl fun h _ => ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (Path.jointMass_nonneg hδ hη ht hn x g h),
    smul_eq_mul, integral_map (by fun_prop) hm.aestronglyMeasurable, hc]

/-- Each endpoint contributes one signed root at its own coordinate.
Coincident endpoints therefore contribute the loading itself. -/
private def factor (x : Fin n → Label ℓ) (signal : Bool) (a : Atom)
    (f : Place a n) (i : Fin n) (t : ℝ) : ℝ :=
  if signal then
    (if i = f 0 then sign (x i) * Real.sqrt t else 1) *
    (if i = f (Fin.last a.1) then sign (x i) * Real.sqrt t else 1)
  else 1

private theorem term_prod (signal : Bool) (a : Atom) (f : Place a n)
    (x : Fin n → Label ℓ) (g : Graph n) (h : Fin n → Fin ℓ) (t : Fin n → ℝ) :
    term signal a f ((x,g,h),t) = hit a f g * ∏ i, factor x signal a f i (t i) := by
  cases signal
  · simp [term, factor]
  · simp only [term, factor, signedRoot, ite_true, prod_mul_distrib, prod_ite_eq',
      mem_univ, mul_assoc]

variable [∀ i, IsProbabilityMeasure (b i)]

private theorem factor_integral (hb : Moments η e b) (signal : Bool) (a : Atom)
    (f : Place a n) (x : Fin n → Label ℓ) :
    (∏ i, ∫ t, factor x signal a f i t ∂b (x i).1) =
      if signal then endpoint e a.1 (x ∘ f) else 1 := by
  cases signal
  · simp [factor]
  simp only [endpoint, ite_true, Function.comp_apply]
  by_cases h : a.1 = 0
  · rw [ite_eq_left h]
    have h0 : Fin.last a.1 = 0 := Fin.ext (by simpa using h)
    rw [prod_eq_single (f 0)]
    · refine Eq.trans ?_ (hb.2.1 _)
      refine integral_congr_ae ?_
      filter_upwards [hb.1 (x (f 0)).1] with t ht
      cases hs : (x (f 0)).2 <;> simp [factor, h0, sign, hs, Real.mul_self_sqrt ht.1]
    · intro i _ hi
      simp [factor, h0, hi]
    · simp
  · rw [ite_eq_right h]
    have hne : f 0 ≠ f (Fin.last a.1) := fun h' => h
      (by simpa using congrArg Fin.val (f.injective h').symm)
    have hi (i : Fin n) : (∫ t, factor x true a f i t ∂b (x i).1) =
        (if i = f 0 then sign (x i) * e.2.1 (x i).1 else 1) *
        (if i = f (Fin.last a.1) then sign (x i) * e.2.1 (x i).1 else 1) := by
      by_cases h₁ : i = f 0
      · subst i
        simp [factor, hne, integral_const_mul, hb.2.2.1]
      · by_cases h₂ : i = f (Fin.last a.1) <;>
          simp [factor, h₁, h₂, integral_const_mul, hb.2.2.1, hne.symm]
    simp_rw [hi]
    rw [prod_mul_distrib]
    simp only [prod_ite_eq', mem_univ, ite_true]
    ring

private theorem product_factor_integral (signal : Bool) (a : Atom) (f f' : Place a n)
    (hd : ¬∃ i j, f i = f' j) (x : Fin n → Label ℓ) (i : Fin n) :
    (∫ t, factor x signal a f i t * factor x signal a f' i t ∂b (x i).1) =
      (∫ t, factor x signal a f i t ∂b (x i).1) * ∫ t, factor x signal a f' i t ∂b (x i).1 := by
  by_cases h : ∃ j, i = f j
  · obtain ⟨j, rfl⟩ := h
    have hh (k) : f j ≠ f' k := fun he => hd ⟨j, k, he⟩
    have hz (t) : factor x signal a f' (f j) t = 1 := by simp [factor, hh]
    simp [hz]
  · push Not at h
    have hz (t) : factor x signal a f i t = 1 := by simp [factor, h]
    simp [hz]

variable [NeZero ℓ]

/-- Mean of one placed line after integrating the loading coordinates.
For a line of length zero the first loading moment replaces the two roots. -/
theorem term_integral (hδ : 0 < δ) (hη : InBox δ R η) (ht : |e.2.2| ≤ 1)
    (hb : Moments η e b) (hn : 2*R^2/δ ≤ n) (signal : Bool) (a : Atom) (f : Place a n) :
    (∫ v, term signal a f v ∂vertexLaw n η e.2.2 b) =
      jointAvg η e.2.2 (fun x g =>
        hit a f g * (if signal then endpoint e a.1 (x ∘ f) else 1)) := by
  apply integral_vertexLaw_eq_jointAvg hδ hη ht hn (term_measurable signal a f)
    (term_integrable hδ hη ht hb hn signal a f)
  intro x g h
  simp only [term_prod, loadingLaw]
  rw [integral_const_mul, integral_fintype_prod_eq_prod (E := fun _ => ℝ)
    (factor x signal a f), factor_integral hb]

/-- The conditional integrals for disjoint embeddings factor coordinate by coordinate. -/
theorem term_mul_integral (hδ : 0 < δ) (hη : InBox δ R η) (ht : |e.2.2| ≤ 1)
    (hb : Moments η e b) (hn : 2*R^2/δ ≤ n) (signal : Bool) (a : Atom) (f f' : Place a n)
    (hd : ¬∃ i j, f i = f' j) :
    (∫ v, term signal a f v * term signal a f' v ∂vertexLaw n η e.2.2 b) =
      jointAvg η e.2.2 (fun x g =>
        hit a f g * (if signal then endpoint e a.1 (x ∘ f) else 1) *
        (hit a f' g * (if signal then endpoint e a.1 (x ∘ f') else 1))) := by
  apply integral_vertexLaw_eq_jointAvg hδ hη ht hn
    ((term_measurable signal a f).mul (term_measurable signal a f'))
    (term_mul_integrable hδ hη ht hb hn signal a f f')
  intro x g h
  simp only [Pi.mul_apply, term_prod, loadingLaw]
  simp_rw [mul_mul_mul_comm (hit a f g) _ (hit a f' g), ← prod_mul_distrib]
  rw [integral_const_mul, integral_fintype_prod_eq_prod (E := fun _ => ℝ)
    (fun i t => factor x signal a f i t * factor x signal a f' i t)]
  simp_rw [product_factor_integral signal a f f' hd x, prod_mul_distrib,
    factor_integral hb]

end GraphClustering.LocalLaw
end
