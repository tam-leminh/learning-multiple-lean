module

public import EarlyLimit

/-! Lemma 11. Prior probability of a successful randomized estimate on the early residual event. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Replicate GraphClustering.Interval GraphClustering.Few GraphClustering.Inference GraphClustering.SearchLimit GraphClustering.Cube GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.Early
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering


variable {ℓ : ℕ} [NeZero ℓ] {i j : Fin ℓ} {g : Given} {P : Population ℓ}
variable {U : Set (Cube.Coords ℓ)} {z : Point i j g}
variable {r K a u δ T δ₀ B₀ B₁ B₂ b α w : ℝ} {m : ℕ} {levels : ℕ → ℝ}
variable {h : Region P a u U z r K}

/-- The common uniform prior is fixed before the sequence of levels, the split
and the positive margin. The supremum includes estimators using the auxiliary
types and any randomized observation kernel. -/
theorem lemma11 (hij : i < j) (hm : m = 2*dimension ℓ g)
    (e : Limits h δ T δ₀ B₀ B₁ B₂) (hb : 1 ≤ b)
    (hl : Tendsto levels atTop (𝓝 1)) (hu : ∀ᶠ n in atTop, levels n ≤ 1)
    (hα : 0 < α) (hα' : α < 1) (hw : 0 < w) :
    Tendsto (fun n => ⨆ p : ℕ, ⨆ _ : Probe.Side n p b,
      earlySuccess h m n p B₂ (levels n) α w) atTop (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  obtain ⟨x,_,hx,hx'⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
  have hp := ENNReal.ofReal_pos.mp hx
  obtain ⟨ξ,hξ,hξ'⟩ := exists_between (show 0 < min 1 (x/5) by positivity)
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hξ'
  filter_upwards [joint_bound hij hm e hb hl hu hα hα' hw hξ h1] with n hn
  exact iSup_le fun p => iSup_le fun hs => (hn p hs).1.trans
    ((ENNReal.ofReal_le_ofReal (by linarith only [h2])).trans hx'.le)

end GraphClustering
end
