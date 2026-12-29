module

public import TrialRisk
public import UniformDesignFive
public import UniformLemma14

/-! One finite design verifies the first accepted trial, the accuracy
bound and the risk in the experiment with any side information. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.UniformDesign

open Inference LocalLaw TrialSearch

/-- Theorem 5(iii). One fixed plan and one polynomial work uniformly
over the levels up to Λ. The same generator covers every input and seed.
The estimator ignores any side information in the decision experiment. -/
theorem theorem5_iii {ℓ : ℕ} (F : Classes ℓ) {b Λ : ℝ} (hb : 1 ≤ b) (hΛ : 1 ≤ Λ) :
    letI : NeZero ℓ := ⟨by have := F.size; omega⟩
    ∃ (a : Plan F) (v : Constants) (A d : ℕ), ∀ᶠ c₂ : ℝ in atTop, ∃ C : ℝ, 0 < C ∧
      ∀ᶠ n : ℕ in atTop, ∃ h : UniformLayout.Ready n a.k a.B₂,
      (∀ p : ℕ, Measurable (a.output (n:=n) (p:=p) Λ c₂) ∧
        let q := Five.code (ℓ := ℓ) v p h
        ∀ Y z, let r := Five.evaluate v q a.B₁ a.K Λ c₂ a.t Y z a.k
          r.work ≤ A*(n+p+1)^d ∧ r.safe ∧
          r.value = (a.slot Λ c₂ (Y,z), a.output Λ c₂ (Y,z))) ∧
      ∀ l : ℝ, c₂*(log n/n)^(1/3:ℝ) ≤ l-1 → l ≤ Λ →
        (∀ p, Probe.Side n p b → ∀ (P : Population ℓ), P ∈ F.atLevel l →
          1-(a.K+1+ℓ)/(n:ℝ)^2 ≤ (a.sample P n p).real {w | a.returned Λ c₂ P w} ∧
          1-C/(n:ℝ)^2 ≤ (a.sample P n p).real
            {w | |a.output Λ c₂ w - P.covariance| ≤ C*√((log n/n)^(1/3:ℝ))}) ∧
        (∀ g : Cube.Given, GraphSample.risk F g (a.rule Λ c₂) b n l
          (C*√((log n/n)^(1/3:ℝ))) ≤ ENNReal.ofReal (C/(n:ℝ)^2)) := by
  let _ : NeZero ℓ := ⟨by have := F.size; omega⟩
  obtain ⟨a,A,d,ha⟩ := Uniform.lemma14 F hb hΛ
  refine ⟨a,constants F,A,d,?_⟩
  filter_upwards [ha] with c₂ h
  refine ⟨a.factor c₂,a.factor_pos c₂,?_⟩
  filter_upwards [h.2,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (4*F.R^2/F.δ))] with n hn hg
  obtain ⟨hs,hv,hq,ht⟩ := hn
  refine ⟨hs,?_,?_⟩
  · intro p
    refine ⟨a.measurable Λ c₂,fun Y z => ?_⟩
    simp only [Five.code_eq,Five.evaluate_eq]
    exact ⟨(hq p).1,(hq p).2 Y z⟩
  rw [← Replicate.rho_eq hv.hn]
  exact fun l hl hu => ⟨fun p hp P hP =>
    ⟨ht p hp P l hP hl hu,hv.risk h.1 hp hP hl hu⟩,fun g => hv.uniform_risk h.1 g hg hl hu⟩

end GraphClustering.UniformDesign
end
