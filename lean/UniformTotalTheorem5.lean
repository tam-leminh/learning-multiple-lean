module

public import UniformTotalInitial

/-! One estimator and one polynomial for all dimensions. A single fixed
calibration suffices for every larger separation parameter. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real
open scoped ENNReal
namespace GraphClustering.UniformTotal

open Inference LocalLaw TrialSearch UniformLayout UniformDesign

/-- Theorem 5(iii). The estimator, the cost bound and the accuracy
constant are fixed before the separation parameter. The statement
includes success for every population and the uniform decision risk. -/
theorem theorem5_iii {ℓ : ℕ} (F : Classes ℓ) {b Λ : ℝ} (hb : 1 ≤ b) (hΛ : 1 ≤ Λ) :
    letI : NeZero ℓ := ⟨by have := F.size; omega⟩
    ∃ (a : Plan F) (v : Constants) (N A d : ℕ) (u C : ℝ), 0 < u ∧ 0 < C ∧
      let f := single a N Λ u
      ProbabilityLaws F f ∧
      (∀ n : ℕ, ∃ h : N ≤ n → Ready n a.k a.B₂, ∀ (p : ℕ)
        (Y : TrialSearch.Raw n p) (z : TrialSearch.Seed ℓ n p a.k a.B₂),
          let r := five v N a.k a.B₁ a.B₂ a.K Λ u a.t h Y z
          r.safe ∧ r.value.1 = (if N ≤ n then a.slot Λ u (Y,z) else none) ∧
          (∀ i, r.value.2 = (f i n p).output (Y,z)) ∧ r.work ≤ A*(n+p+1)^d) ∧
      ∀ c₂ : ℝ, u ≤ c₂ → ∀ n : ℕ, 0 < n → ∀ l : ℝ,
        c₂*(log n/n)^(1/3:ℝ) ≤ l-1 → l ≤ Λ →
        (∀ p, Probe.Side n p b → ∀ P : Population ℓ, P ∈ F.atLevel l →
          ∀ i, 1-C/(n:ℝ)^2 ≤ success (GraphSample.law P 1 n p) (f i n p)
            P.covariance (C*√((log n/n)^(1/3:ℝ)))) ∧
        (∀ g : Cube.Given, GraphSample.risk F g f b n l
          (C*√((log n/n)^(1/3:ℝ))) ≤ ENNReal.ofReal (C/(n:ℝ)^2)) := by
  let _ : NeZero ℓ := ⟨by have := F.size; omega⟩
  obtain ⟨a,v,A,d,ha⟩ := UniformDesign.theorem5_iii F hb hΛ
  obtain ⟨u,hu,C,hC,he⟩ := ((eventually_gt_atTop 0).and ha).exists
  obtain ⟨N,hN⟩ := eventually_atTop.1 (he.and (tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (4*F.R^2/F.δ))))
  refine ⟨a,v,N,2*N+11+A,d+1,u,enlarge C N,hu,enlarge_pos hC N,probability_laws F _,?_,?_⟩
  · intro n
    let h : N ≤ n → Ready n a.k a.B₂ := fun e => (hN n e).1.choose
    refine ⟨h,fun p Y z => ?_⟩
    exact five_correct (A := A) (d := d) a v h Y z
      (fun e => (((hN n e).1.choose_spec.1 p).2 Y z))
  intro c₂ hc₂ n hn l hl hΛ'
  have hl' : u * rate n ≤ l-1 :=
    (mul_le_mul_of_nonneg_right hc₂ (rate_nonneg hn)).trans hl
  have h (p : ℕ) (hp : Probe.Side n p b) (P : Population ℓ) (hP : P ∈ F.atLevel l)
      (i : CandidateNet.Info) :=
    full_accuracy (N := N) P hP hn (a.rule Λ u i n p)
      (default : TrialSearch.Seed ℓ n p a.k a.B₂) hC (fun e => by
        have := GraphSample.original_prob P p F.positive (F.box _ hP.1) (hN n e).2
        refine ⟨GraphSample.graph_prob P 1 n p,?_⟩
        let g : Cube.Given := fun _ => false
        exact (failure_of_risk F g (a.rule Λ u) hp P hP).trans
          (((hN n e).1.choose_spec.2 l hl' hΛ').2 g))
  refine ⟨fun p hp P hP i => (h p hp P hP i).1,?_⟩
  intro g
  exact iSup_le fun p => iSup_le fun hp => iSup_le fun P => iSup_le fun hP =>
    (h p hp P hP (CandidateNet.supplied g P)).2

end GraphClustering.UniformTotal
end
