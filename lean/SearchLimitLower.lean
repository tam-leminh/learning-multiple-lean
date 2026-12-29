module

public import SearchLimitResidual
public import ReplicateScales

/-! Lower comparison for the residual score and clock used in the product experiment. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.GaussianPath
open scoped Topology NNReal ENNReal Classical
namespace GraphClustering.SearchLimit

open GraphClustering.Probe GraphClustering.Replicate

variable {m n p : ℕ} {C δ ε α : ℝ} {levels : ℕ → ℝ}


theorem clock_range (levels : ℕ → ℝ) :
    ∀ᶠ n in atTop, clock (levels n) n ≤ log n / 6 :=
  (eventually_gt_atTop 0).mono fun _ hn => clock_bound hn _

theorem score_matched (m : ℕ) (hl : Tendsto levels atTop (𝓝 1))
    (hC : 1 ≤ C) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ {p : ℕ}, Side n p C → ∀ (G : Fin m → Op n),
      (∀ i, WeightOK (G i)) → (∀ i, tr ((G i)^4) ≤ C*n) →
      Matched m (last (levels n) n) (standard m n p) (score G) m δ := by
  filter_upwards [residual_matched m (clock_inf hl) (clock_range levels) hC hδ] with n hn
  intro p hs G hG ht
  let _ : NeZero p := ⟨hs.hp.ne'⟩
  have h := hn (aspect hs le_rfl) (fun i => entries (G i))
    (fun i => symm_entries (hG i).symm)
    (fun i => (trace_entries_pow (G i) 2).trans (hG i).trace)
    (fun i => (trace_entries_pow (G i) 4).trans_le (ht i))
  exact h.push (bundle_law m n p) (mscore G) fun _ _ _ => rfl

/-- Conditional probability of the strict early-win event of Lemma 11.
The error bound is uniform in the feature dimension and all retained matrices. -/
theorem score_ahead (hm : 0 < m) (hl : Tendsto levels atTop (𝓝 1))
    (hC : 1 ≤ C) (hα : 0 < α) (hα' : α < 1) (b : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ {p : ℕ}, Side n p C → ∀ (G : Fin m → Op n),
      (∀ i, WeightOK (G i)) → (∀ i, tr ((G i)^4) ≤ C*n) →
      |(standard m n p).real (ahead (lowerSplit α (clock (levels n) n)) (last (levels n) n)
        (b * √(m * clock (levels n) n)) (score G)) - chance α b| < ε := by
  filter_upwards [score_matched m hl hC (half_pos hε),
    lower_uniform.{0} hm (clock_inf hl) hα hα' b (Nat.cast_nonneg m) hε] with n hn hu
  intro p hs G hG ht
  exact hu _ _ (hn hs G hG ht)

theorem score_tight (hm : 0 < m) (hl : Tendsto levels atTop (𝓝 1))
    (hC : 1 ≤ C) (hα : 0 < α) (hα' : α < 1) (hε : 0 < ε) :
    ∃ η₀ K₀ : ℝ, 0 < η₀ ∧ 4 * η₀ < K₀ ∧ ∀ᶠ n in atTop,
      ∀ {p : ℕ}, Side n p C → ∀ (G : Fin m → Op n),
      (∀ i, WeightOK (G i)) → (∀ i, tr ((G i)^4) ≤ C*n) →
      ∀ η K : ℝ, η ≤ η₀ → K₀ ≤ K →
      (standard m n p).real (outside (lowerSplit α (clock (levels n) n))
        √(m * clock (levels n) n) η K (score G)) < ε := by
  obtain ⟨η₀,K₀,hη,hK,h⟩ := tight_uniform.{0} hm (clock_inf hl) hα hα' (Nat.cast_nonneg m) hε
  refine ⟨η₀,K₀,hη,hK,?_⟩
  filter_upwards [score_matched m hl hC (by positivity : 0 < ε/8),h] with n hn hu
  intro p hs G hG ht
  exact hu _ _ (hn hs G hG ht)

end GraphClustering.SearchLimit
end
