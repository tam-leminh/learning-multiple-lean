module

public import RegimeWindow

/-! The exact threshold for uniform consistency near the recovery boundary. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.Inference GraphClustering.PairTest GraphClustering.Replicate GraphClustering.Cube GraphClustering.Interval GraphClustering.Few GraphClustering.GraphSample
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering


variable {ℓ : ℕ} {b : ℝ}

/-- Theorem 5(ii). The constant is chosen before the level sequence, the
dimensions, and the network count. Below threshold every shrinking tolerance
has minimax error probability tending to one. -/
theorem theorem5_ii (F : Classes ℓ) (g : Given) (hb : 1 ≤ b) :
    ∃ c : ℝ, 0 < c ∧ ∀ levels : ℕ → ℝ, Tendsto levels atTop (𝓝 1) →
    (∀ᶠ n in atTop, levels n - 1 ≤ c * (log n/n)^(1/3:ℝ)) →
    ∀ ps : ℕ → ℕ, (∀ᶠ n in atTop, Probe.Side n (ps n) b) → ∀ m : ℕ,
      ((∃ f : GraphSample.Rule m, Consistent F g f ps levels) ↔ 2 * dimension ℓ g ≤ m) ∧
      (m < 2 * dimension ℓ g → ∀ ε : ℕ → ℝ, (∀ n, 0 < ε n) → Tendsto ε atTop (𝓝 0) →
        Tendsto (fun n => tail F g m n (ps n) (levels n) (ε n)) atTop (𝓝 1)) := by
  obtain ⟨c,hc,hfew⟩ := window_few F g hb
  refine ⟨c,hc,?_⟩
  intro levels hl ha ps hs m
  have hw : CandidateNet.Window levels c := by
    refine ⟨hl,?_⟩
    filter_upwards [ha] with n hn
    exact max_le hn (mul_nonneg hc.le (Real.rpow_nonneg
      (div_nonneg (log_natCast_nonneg n) (Nat.cast_nonneg n)) _))
  refine ⟨⟨?_,?_⟩,fun hm => hfew levels hw m hm ps hs⟩
  · rintro ⟨f,hf⟩
    exact le_of_not_gt fun hm => no_limit _ (hfew levels hw m hm ps hs) (consistent_tail hf)
  · intro hm
    obtain ⟨f,hf⟩ := curve_rule F g hm
    exact ⟨f,hf.consistent hb hs hc hw⟩

end GraphClustering
end
