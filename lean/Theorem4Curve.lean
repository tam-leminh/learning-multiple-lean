module

public import ArcLimit

/-! The statistical assertion in Theorem 4(i), including the minimax equality in (arc). -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.Inference GraphClustering.PairTest GraphClustering.Replicate GraphClustering.Early GraphClustering.Interval GraphClustering.Cube GraphClustering.SearchLimit GraphClustering.GraphSample
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering


variable {ℓ m : ℕ} {g : Given}

/-- A single rule attains the exact minimax probability limit simultaneously
for all the indicated levels, dimensions and exponents. -/
theorem theorem4_curve (F : Classes ℓ) (hm : m = 2 * dimension ℓ g) :
    ∃ f : GraphSample.Rule m, ∀ b : ℝ, 1 ≤ b → ∀ ps : ℕ → ℕ,
    (∀ᶠ n in atTop, Probe.Side n (ps n) b) → ∀ levels : ℕ → ℝ,
    Tendsto levels atTop (𝓝 1) → (∀ᶠ n in atTop, levels n ≤ 1) →
    ∀ α : ℝ, 0 < α → α < 1 →
      Tendsto (fun n => tail F g m n (ps n) (levels n) (exp (-α * clock (levels n) n)))
        atTop (𝓝 (ENNReal.ofReal (2 / π * arcsin √α))) ∧
      Tendsto (fun n => fixedRisk F g f n (ps n) (levels n) (exp (-α * clock (levels n) n)))
        atTop (𝓝 (ENNReal.ofReal (2 / π * arcsin √α))) := by
  obtain ⟨f,hf⟩ := curve_rule F g hm.ge
  exact ⟨f,fun b hb _ hp levels hl hu α hα hα' => attains F hm hb hl hu hα hα' hp
    (hf b hb 1 one_pos levels (below_window hl hu) α hα hα')⟩

end GraphClustering
end
