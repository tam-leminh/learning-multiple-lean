module

public import Theorem4Curve
public import UniformWindow

/-! The polynomial-time estimator and its sharp limit on the observed graphs and features. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.Inference GraphClustering.PairTest GraphClustering.Replicate GraphClustering.GraphApprox GraphClustering.Path.Color GraphClustering.GraphSample GraphClustering.GraphRandom
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Uniform


variable {ℓ m : ℕ} {g : Cube.Given}

/-- Theorem 4(i). The generated rule attains the minimax limit. A single
polynomial bounds its arithmetic and random-bit cost at every large size,
on every input and every realization of its seed. -/
theorem theorem4_first (F : Classes ℓ) (hm : m = 2 * Cube.dimension ℓ g) :
    letI : NeZero ℓ := ⟨by have := F.size; omega⟩
    letI : NeZero m := ⟨by rw [hm]; exact (minimum_pos F g).ne'⟩
    ∃ (B₁ B₂ : ℝ) (S : CandidateNet.Setup F B₁) (k : ℕ),
      let f : GraphSample.Rule m := GraphRandom.rule S B₂ g k
      (∃ A d : ℕ, ∀ᶠ n : ℕ in atTop, ∃ h : UniformLayout.Ready n k B₂, ∀ p : ℕ,
        let c := UniformFour.code F g m p h
        ∀ (a : CandidateNet.Info) (Y : Data m n p) (w : SeedBits m n B₂ k),
          c.Safe S a Y w.1 w.2 ∧ c.run S a Y w.1 w.2 = (f a n p).output (Y,w) ∧
          c.work S a Y k ≤ A * (n+p+1)^d) ∧
      ∀ b : ℝ, 1 ≤ b → ∀ ps : ℕ → ℕ, (∀ᶠ n in atTop, Probe.Side n (ps n) b) →
      ∀ levels : ℕ → ℝ, Tendsto levels atTop (𝓝 1) → (∀ᶠ n in atTop, levels n ≤ 1) →
      ∀ α : ℝ, 0 < α → α < 1 →
        Tendsto (fun n => tail F g m n (ps n) (levels n) (exp (-α * clock (levels n) n)))
          atTop (𝓝 (ENNReal.ofReal (2 / π * arcsin √α))) ∧
        Tendsto (fun n => fixedRisk F g f n (ps n) (levels n) (exp (-α * clock (levels n) n)))
          atTop (𝓝 (ENNReal.ofReal (2 / π * arcsin √α))) := by
  let _ : NeZero ℓ := ⟨by have := F.size; omega⟩
  let _ : NeZero m := ⟨by rw [hm]; exact (minimum_pos F g).ne'⟩
  obtain ⟨B₁,B₂,S,k,hc,hf⟩ := lemma7_i F hm
  refine ⟨B₁,B₂,S,k,hc,?_⟩
  exact fun b hb _ hp levels hl hu α hα hα' => attains F hm hb hl hu hα hα' hp
    (hf b hb 1 one_pos levels (below_window hl hu) α hα hα')

end GraphClustering.Uniform
end
