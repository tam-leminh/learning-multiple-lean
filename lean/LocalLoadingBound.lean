module

public import LocalLoadingMoments

@[expose] public section
noncomputable section
open Finset MeasureTheory GraphClustering.Degree GraphClustering.PairTest
open scoped Classical

namespace GraphClustering.LocalLaw

variable {ℓ n : ℕ}

variable {η : Param ℓ} {e : Triple ℓ} {b : Fin ℓ → Measure ℝ} {δ R τ B : ℝ}

theorem term_measurable (signal : Bool) (a : Atom) (f : Place a n) :
    Measurable (term (ℓ := ℓ) signal a f) := by
  have hh : Measurable (fun v : Vertex n ℓ => hit a f v.1.2.1) :=
    (measurable_of_countable (hit a f)).comp (measurable_fst.comp (measurable_snd.comp measurable_fst))
  have hr (i : Fin n) : Measurable (fun v : Vertex n ℓ => signedRoot v i) := by
    exact ((measurable_of_countable (fun x : Fin n → Label ℓ => sign (x i))).comp
      (measurable_fst.comp measurable_fst)).mul
      (Real.continuous_sqrt.measurable.comp ((measurable_pi_apply _).comp measurable_snd))
  cases signal
  · exact hh
  · exact (hh.mul (hr _)).mul (hr _)

private theorem abs_term_le (signal : Bool) (a : Atom) (f : Place a n)
    (v : Vertex n ℓ) (hv : ∀ i, v.2 i ∈ Set.Icc (0 : ℝ) 2) :
    |term signal a f v| ≤ 2 := by
  have h : |hit a f v.1.2.1| ≤ 1 := by unfold hit; split <;> norm_num
  have hr (i : Fin n) : |signedRoot v i| ≤ Real.sqrt 2 := by
    rw [signedRoot, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hs : |sign (v.1.1 i)| = 1 := by unfold sign; split <;> norm_num
    rw [hs, one_mul]
    exact Real.sqrt_le_sqrt (hv i).2
  cases signal
  · exact h.trans (by norm_num)
  · simp only [term, ite_true, abs_mul]
    refine le_trans (mul_le_mul
      (mul_le_mul h (hr _) (abs_nonneg _) zero_le_one) (hr _) (abs_nonneg _)
      (by positivity)) ?_
    rw [one_mul, Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]

variable [NeZero ℓ] [∀ i, IsProbabilityMeasure (b i)]

theorem term_integrable (hδ : 0 < δ) (hη : InBox δ R η) (ht : |e.2.2| ≤ 1)
    (hb : Moments η e b) (hn : 2*R^2/δ ≤ n) (signal : Bool) (a : Atom) (f : Place a n) :
    Integrable (term signal a f) (vertexLaw n η e.2.2 b) := by
  have : IsProbabilityMeasure (vertexLaw n η e.2.2 b) := vertexLaw_prob hδ hη ht hn
  refine Integrable.of_bound (term_measurable _ _ _).aestronglyMeasurable 2 ?_
  filter_upwards [vertexLaw_support η e.2.2 hb.1] with v hv
  exact abs_term_le signal a f v hv

theorem term_mul_integrable (hδ : 0 < δ) (hη : InBox δ R η) (ht : |e.2.2| ≤ 1)
    (hb : Moments η e b) (hn : 2*R^2/δ ≤ n) (signal : Bool) (a : Atom)
    (f f' : Place a n) :
    Integrable (fun v => term signal a f v * term signal a f' v) (vertexLaw n η e.2.2 b) := by
  have : IsProbabilityMeasure (vertexLaw n η e.2.2 b) := vertexLaw_prob hδ hη ht hn
  refine Integrable.of_bound
    ((term_measurable _ _ _).mul (term_measurable _ _ _)).aestronglyMeasurable (2*2) ?_
  filter_upwards [vertexLaw_support η e.2.2 hb.1] with v hv
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (abs_term_le signal a f v hv) (abs_term_le signal a f' v hv)
    (abs_nonneg _) (by norm_num)

/-- The union of required edges suffices for the upper bound, even when
the endpoints are repeated or the two embeddings intersect. -/
theorem term_mul_bound (hδ : 0 < δ) (hη : InBox δ R η) (ht : |e.2.2| ≤ 1)
    (hb : Moments η e b) (hn : 2*R^2/δ ≤ n) (signal : Bool) (a : Atom)
    (f f' : Place a n) :
    |∫ v, term signal a f v * term signal a f' v ∂vertexLaw n η e.2.2 b| ≤
      4 * graphAvg η e.2.2 (fun g =>
        if ∀ w ∈ edges (line a.1) f ∪ edges (line a.1) f', g w = true then 1 else 0) := by
  have : IsProbabilityMeasure (vertexLaw n η e.2.2 b) := vertexLaw_prob hδ hη ht hn
  let A : Set (Graph n) := {g | ∀ w ∈ edges (line a.1) f ∪ edges (line a.1) f', g w = true}
  let S : Set (Vertex n ℓ) := {v | v.1.2.1 ∈ A}
  have hS : MeasurableSet S := (measurable_fst.comp (measurable_snd.comp measurable_fst))
    (Set.Finite.measurableSet (Set.toFinite A))
  have hi : Integrable (S.indicator fun _ => (4 : ℝ)) (vertexLaw n η e.2.2 b) :=
    (integrable_const _).indicator hS
  rw [← Real.norm_eq_abs]
  refine le_trans (norm_integral_le_of_norm_le hi ?_) ?_
  · filter_upwards [vertexLaw_support η e.2.2 hb.1] with v hv
    rw [Real.norm_eq_abs]
    by_cases hs : v ∈ S
    · rw [Set.indicator_of_mem hs, abs_mul, show (4:ℝ) = 2 * 2 by norm_num]
      exact mul_le_mul (abs_term_le signal a f v hv) (abs_term_le signal a f' v hv)
        (abs_nonneg _) (by norm_num)
    · have hz : ¬(occurs (line a.1) a.2 f v.1.2.1 ∧ occurs (line a.1) a.2 f' v.1.2.1) := by
        intro h
        apply hs
        intro w hw
        exact (mem_union.mp hw).elim (h.1.1 w) (h.2.1 w)
      rw [Set.indicator_of_notMem hs]
      rcases not_and_or.mp hz with h | h <;> simp [term, hit, h]
  · rw [integral_indicator_const _ hS, smul_eq_mul, mul_comm]
    unfold S
    rw [vertexLaw_graph hδ hη ht hn A]
    exact le_of_eq (congrArg (fun F => 4 * graphAvg η e.2.2 F)
      (show A.indicator (fun _ => (1:ℝ)) = _ from by
        funext g
        by_cases h : g ∈ A
        · rw [Set.indicator_of_mem h]
          exact Eq.symm (ite_eq_left h)
        · rw [Set.indicator_of_notMem h]
          exact Eq.symm (ite_eq_right h)))

end GraphClustering.LocalLaw
end
