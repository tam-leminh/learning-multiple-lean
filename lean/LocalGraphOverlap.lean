module

public import LocalGraphConverges
public import LocalMatrixTrace

/-! The off-diagonal part of the normalized trace is negligible if the
expected number of distinct paths with common endpoints stays bounded. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Finset GraphClustering.Degree
open scoped Classical
namespace GraphClustering.LocalLaw

variable {n ℓ : ℕ} {δ R τ : ℝ} {η : Param ℓ}

/-- Ordered pairs of different simple paths with the same endpoints.
The vertex degree restrictions can be discarded for this upper bound. -/
def parallelCount (j k : ℕ) (g : Graph n) : ℝ :=
  ∑ f : Placement j n, ∑ u : Placement k n, if DifferentPaths f u then
    (if ∀ e ∈ edges (line j) f ∪ edges (line k) u, g e = true then 1 else 0) else 0

private theorem parallelCount_nonneg (j k : ℕ) (g : Graph n) : 0 ≤ parallelCount j k g := by
  refine sum_nonneg fun _ _ => sum_nonneg fun _ _ => ?_
  split_ifs <;> simp

theorem parallelCount_avg (j k : ℕ) (η : Param ℓ) (τ : ℝ) :
    graphAvg (n := n) η τ (parallelCount j k) =
      ∑ f : Placement j n, ∑ u : Placement k n, if DifferentPaths f u then
        graphAvg η τ (fun g => if ∀ e ∈ edges (line j) f ∪ edges (line k) u, g e = true
          then 1 else 0) else 0 := by
  unfold parallelCount
  rw [graph_sum]
  refine sum_congr rfl fun f _ => ?_
  rw [graph_sum]
  refine sum_congr rfl fun u _ => ?_
  by_cases h : DifferentPaths f u
  · simp [h]
  · simp [h, graphAvg, edgeAvg]

variable [NeZero ℓ] {b : Fin ℓ → Measure ℝ} [∀ i, IsProbabilityMeasure (b i)]

theorem vertexLaw_eventually_prob (hδ : 0 < δ) (hη : InBox δ R η) (ht : |τ| ≤ 1) :
    ∀ᶠ n in atTop, IsProbabilityMeasure (PairTest.vertexLaw n η τ b) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (2 * R^2 / δ))] with n hn
  exact PairTest.vertexLaw_prob hδ hη ht hn

theorem parallelCount_converges (j k : ℕ) (hδ : 0 < δ) (hη : InBox δ R η) (ht : |τ| ≤ 1)
    {C : ℝ} (hC : ∀ n : ℕ, 0 < n → 2*R^2/δ ≤ n →
      graphAvg (n := n) η τ (parallelCount j k) ≤ C) :
    Converges (fun n => PairTest.vertexLaw n η τ b)
      (fun n v => parallelCount j k v.1.2.1 / n) 0 := by
  intro ε hε
  have hlim : Tendsto (fun n : ℕ => C / (n : ℝ) / ε) atTop (𝓝 0) := by
    simpa using (tendsto_natCast_atTop_atTop.const_div_atTop C).div_const ε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (2 * R^2 / δ)), eventually_gt_atTop (0 : ℕ)] with n hN hn
  let A : Set (Graph n) := {g | ε < |parallelCount j k g / n - 0|}
  change (PairTest.vertexLaw n η τ b).real {v | v.1.2.1 ∈ A} ≤ _
  rw [PairTest.vertexLaw_graph hδ hη ht hN A]
  calc
    _ ≤ graphAvg η τ (fun g : Graph n => parallelCount j k g / n / ε) := by
      apply graph_mono hδ hη ht hN
      intro g
      have hpos := div_nonneg (parallelCount_nonneg j k g) (Nat.cast_nonneg n)
      by_cases hg : g ∈ A
      · rw [Set.indicator_of_mem hg]
        change ε < |parallelCount j k g / n - 0| at hg
        rw [sub_zero, abs_of_nonneg hpos] at hg
        exact (one_le_div hε).mpr hg.le
      · rw [Set.indicator_of_notMem hg]
        exact div_nonneg hpos hε.le
    _ = graphAvg (n := n) η τ (parallelCount j k) / n / ε := by
      simp only [graphAvg, edgeAvg, div_eq_mul_inv, ← mul_assoc, ← sum_mul]
    _ ≤ _ := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
      (hC n hn hN) (Nat.cast_nonneg _)) hε.le

end GraphClustering.LocalLaw
end
