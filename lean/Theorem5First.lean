module

public import LoadTwoPoint
public import RowStatsUpper

/-! The minimax mean squared error at a fixed subcritical level. -/

@[expose] public section
noncomputable section
open Filter MeasureTheory GraphClustering.Inference GraphClustering.GraphSample
open scoped Topology ENNReal Classical
namespace GraphClustering


/-- Theorem 5(i). The cutoff for the sample size n is independent of
the number m of networks, even when m grows arbitrarily fast. -/
theorem theorem5_i {ℓ : ℕ} (F : Classes ℓ) (g : Cube.Given)
    {l b : ℝ} (hl : 0 < l) (hl' : l < 1) (hb : 1 ≤ b) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n in atTop, ∀ p, Probe.Side n p b →
      ∀ m : ℕ, 0 < m → ENNReal.ofReal (c/m) ≤ mse F g m n p l ∧
        mse F g m n p l ≤ ENNReal.ofReal (C/m) := by
  obtain ⟨c,hc,h₀⟩ := subcritical_lower F g hl hl' hb
  obtain ⟨C,hC,h₁⟩ := RowStats.subcritical_upper F g hl hb
  refine ⟨c,C,hc,hC,?_⟩
  filter_upwards [h₀,h₁] with n hn hn' p hp m hm
  exact ⟨hn p hp m hm,hn' p hp m hm⟩

end GraphClustering
end
