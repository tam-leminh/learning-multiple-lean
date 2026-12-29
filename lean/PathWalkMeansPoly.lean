module

public import PathWalkMeansDefs
public import PathWalkLoading
public import PathWalkMatrix
public import PathWalkTracePolynomial

/-! From the matrix statistic to the comparison mean. In the open form
with one factor, every path contributes to the leading term. In the trace
with two factors, nonmatching paths cost at most the positive excess
budget divided by n. -/

@[expose] public section
noncomputable section
namespace GraphClustering.Path.Walk
open MeasureTheory Degree GraphClustering.Path.Basis
open scoped Classical

variable {ℓ n L j : ℕ} {η : Param ℓ} {δ R τ B D H : ℝ} {Q : Fin ℓ → Measure ℝ}
  [NeZero ℓ] [∀ i, IsProbabilityMeasure (Q i)]

theorem statistic_integral_poly (hδ : 0 < δ) (hη : InBox δ R η)
    (ht : |τ| ≤ 1) (hn : 2*R^2/δ ≤ n) (Q : Fin ℓ → Measure ℝ)
    [∀ i, IsProbabilityMeasure (Q i)] (opened : Bool) (L : ℕ)
    (e : Fin (j+1) → Candidate) :
    (∫ v, statistic opened η L e v ∂comparison n η τ Q) =
      ∫ d, poly η none ∅ (fun k => (e k).t) (Wraw opened e (L := L)) d / n
        ∂Measure.pi (drawLaw (n := n) η τ Q) := by
  rw [comparison_sampler_integral hδ hη ht hn (statistic_measurable _ _ _ _)]
  refine integral_congr_ae ?_
  filter_upwards [drawGraph_upper (ν := Q) hδ hη ht hn] with d hd
  rw [Walk.statistic_expansion opened η L e d hd]
  simp [poly, values, indicator, extra]

theorem open_mean_exact (hδ : 0 < δ) (hη : InBox δ R η)
    (ht : |τ| ≤ 1) (hn : 2*R^2/δ ≤ n) (Q : Fin ℓ → Measure ℝ)
    [∀ i, IsProbabilityMeasure (Q i)] (L : ℕ) (e : Candidate) :
    (∫ v, statistic true η L (fun _ : Fin 1 => e) v ∂comparison n η τ Q) =
      ∫ v, leadingOpen η e L v ∂comparison n η τ Q := by
  rw [statistic_integral_poly hδ hη ht hn Q,
    comparison_sampler_integral hδ hη ht hn (leadingOpen_measurable _ _ _)]
  exact integral_congr_ae (Filter.Eventually.of_forall (poly_open η e L))

theorem statistic_mean_bound (hδ : 0 < δ) (hη : InBox δ R η)
    (ht : |τ| ≤ 1) (hn : 2*R^2/δ ≤ n) (hi : Integrated η τ Q n)
    (hb : Budget η τ B Q n L (j+1) H D) (opened : Bool)
    (e : Fin (j+1) → Candidate) (he : ∀ k, |(e k).t| ≤ Pattern.interactionCap η B)
    (hc : Controlled none ∅ H (Wraw (ℓ := ℓ) (n := n) (L := L) opened e)) :
    |∫ v, statistic opened η L e v ∂comparison n η τ Q| ≤ D := by
  have hR : 0 < R := lt_of_lt_of_le hδ ((hη.rate 0).trans (hη.rate_le 0))
  have hn' : (0:ℝ) < n := lt_of_lt_of_le (by positivity) hn
  rw [statistic_integral_poly hδ hη ht hn Q, integral_div, abs_div,
    abs_of_pos hn', div_le_iff₀ hn']
  exact hb.bound hi he hc

theorem trace_mean_residual (hδ : 0 < δ) (hη : InBox δ R η)
    (ht : |τ| ≤ 1) (hn : 2*R^2/δ ≤ n) (hi : Integrated η τ Q n)
    (hb : Budget η τ B Q n L 2 H D) (e f : Candidate)
    (he : ∀ k, |(![e,f] k).t| ≤ Pattern.interactionCap η B)
    (hc : Controlled none ∅ H (traceResidual
      (Wraw (ℓ := ℓ) (n := n) (L := L) false ![e,f]))) :
    |(∫ v, statistic false η L ![e,f] v ∂comparison n η τ Q) -
      ∫ v, leadingTrace η e f L v ∂comparison n η τ Q| ≤ D / n := by
  have hp := sampler_preserving (ν := Q) hδ hη ht hn
  have hlead : Integrable (fun d => leadingTrace η e f L (sampler d))
      (Measure.pi (drawLaw (n := n) η τ Q)) :=
    (hp.integrable_comp (leadingTrace_measurable η e f L).aestronglyMeasurable).mpr
      (leadingTrace_integrable e f L)
  have hr := (hi (t := fun k => (![e,f] k).t) hc).1.div_const (n:ℝ)
  rw [statistic_integral_poly hδ hη ht hn Q,
    comparison_sampler_integral hδ hη ht hn (leadingTrace_measurable _ _ _ _)]
  simp_rw [poly_trace η e f L]
  rw [integral_add hlead hr, add_sub_cancel_left, integral_div, abs_div,
    show |(n : ℝ)| = n from abs_of_nonneg (Nat.cast_nonneg n)]
  exact div_le_div_of_nonneg_right
    (hb.cyclic hi he hc (traceResidual_support e f)) (Nat.cast_nonneg n)

end GraphClustering.Path.Walk
end
