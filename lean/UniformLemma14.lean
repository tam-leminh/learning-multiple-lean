module

public import TrialRisk
public import UniformFive

/-! Cost of the search returning the first accepted trial and its covariance. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Uniform

open Inference LocalLaw TrialSearch

/-- Lemma 14, Lemma 15 in the paper. The ordered search returns the same
slot as the statistical plan even when several trials pass. -/
theorem lemma14 {ℓ : ℕ} (F : Classes ℓ) {b Λ : ℝ} (hb : 1 ≤ b) (hΛ : 1 ≤ Λ) :
    letI : NeZero ℓ := ⟨by have := F.size; omega⟩
    ∃ (a : Plan F) (A d : ℕ), ∀ᶠ c₂ : ℝ in atTop, 1 ≤ c₂ ∧ ∀ᶠ n : ℕ in atTop,
      ∃ h : UniformLayout.Ready n a.k a.B₂, a.Valid Λ c₂ b n ∧
      (∀ p : ℕ, let q := UniformFive.code F p h
        q.work c₂ a.t a.k ≤ A*(n+p+1)^d ∧
        ∀ Y z, q.Safe F a.B₁ a.K Λ c₂ a.t Y z ∧
          q.answer F a.B₁ a.K Λ c₂ a.t Y z = (a.slot Λ c₂ (Y,z),a.output Λ c₂ (Y,z))) ∧
      ∀ p, Probe.Side n p b → ∀ (P : Population ℓ) (l : ℝ),
        P ∈ F.atLevel l → c₂*Replicate.rho n ≤ l-1 → l ≤ Λ →
          1 - (a.K+1+ℓ)/(n:ℝ)^2 ≤ (a.sample P n p).real {w | a.returned Λ c₂ P w} := by
  let _ : NeZero ℓ := ⟨by have := F.size; omega⟩
  obtain ⟨a,ha⟩ := GraphClustering.lemma14 F hb hΛ
  have hB : 0 < a.B₂ := (CandidateNet.limits F).2.2.trans (a.setup.lower.trans a.middle)
  obtain ⟨A,d,hprogram⟩ := UniformFive.full F a.B₁ a.K Λ hΛ hB a.upper a.t a.k
  refine ⟨a,A,d,?_⟩
  filter_upwards [ha] with c₂ h
  refine ⟨h.1,?_⟩
  filter_upwards [h.2,hprogram] with n hn hprog
  obtain ⟨hs,hq⟩ := hprog
  refine ⟨hs,hn.1,?_,hn.2⟩
  intro p
  obtain ⟨hw,he⟩ := hq p c₂ hn.1.steps_le
  exact ⟨hw,fun Y z => ⟨(he Y z).1,Prod.ext (he Y z).2.1 (he Y z).2.2⟩⟩

end GraphClustering.Uniform
end
