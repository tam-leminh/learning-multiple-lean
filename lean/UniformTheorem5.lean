module

public import TrialRisk
public import UniformFive

/-! The polynomial one-network estimator above the recovery window. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Uniform

open Inference LocalLaw TrialSearch

/-- Theorem 5(iii). One fixed plan and one polynomial work uniformly
over the levels up to Λ. The same generator covers every input and seed.
The estimator ignores any side information in the decision experiment. -/
theorem theorem5_iii {ℓ : ℕ} (F : Classes ℓ) {b Λ : ℝ} (hb : 1 ≤ b) (hΛ : 1 ≤ Λ) :
    letI : NeZero ℓ := ⟨by have := F.size; omega⟩
    ∃ (a : Plan F) (A d : ℕ), ∀ᶠ c₂ : ℝ in atTop, ∃ C : ℝ, 0 < C ∧
      ∀ᶠ n : ℕ in atTop, ∃ h : UniformLayout.Ready n a.k a.B₂,
      (∀ p : ℕ, Measurable (a.output (n:=n) (p:=p) Λ c₂) ∧
        let q := UniformFive.code F p h
        q.work c₂ a.t a.k ≤ A*(n+p+1)^d ∧
        ∀ Y z, q.Safe F a.B₁ a.K Λ c₂ a.t Y z ∧
          (q.answer F a.B₁ a.K Λ c₂ a.t Y z).1 = a.slot Λ c₂ (Y,z) ∧
          q.run F a.B₁ a.K Λ c₂ a.t Y z = a.output Λ c₂ (Y,z)) ∧
      ∀ l : ℝ, c₂*(log n/n)^(1/3:ℝ) ≤ l-1 → l ≤ Λ →
        (∀ p, Probe.Side n p b → ∀ (P : Population ℓ), P ∈ F.atLevel l →
          1-C/(n:ℝ)^2 ≤ (a.sample P n p).real
            {w | |a.output Λ c₂ w - P.covariance| ≤ C*√((log n/n)^(1/3:ℝ))}) ∧
        (∀ g : Cube.Given, GraphSample.risk F g (a.rule Λ c₂) b n l
          (C*√((log n/n)^(1/3:ℝ))) ≤ ENNReal.ofReal (C/(n:ℝ)^2)) := by
  let _ : NeZero ℓ := ⟨by have := F.size; omega⟩
  obtain ⟨a,ha⟩ := statistical F hb hΛ
  have hB : 0 < a.B₂ := (CandidateNet.limits F).2.2.trans (a.setup.lower.trans a.middle)
  obtain ⟨A,d,hprogram⟩ := UniformFive.full F a.B₁ a.K Λ hΛ hB a.upper a.t a.k
  refine ⟨a,A,d,?_⟩
  filter_upwards [ha] with c₂ h
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,?_⟩
  filter_upwards [h,hprogram] with n hn hprog
  obtain ⟨hs,hq⟩ := hprog
  exact ⟨hs,fun p => ⟨a.measurable Λ c₂,hq p c₂ hn.1.steps_le⟩,hn.2⟩

end GraphClustering.Uniform
end
