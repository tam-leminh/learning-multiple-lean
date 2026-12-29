module

public import RiskFixed

/-! Lemma 12(ii). A single positive tolerance works for all estimators under the uniform boundary prior. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Replicate GraphClustering.Interval GraphClustering.Few GraphClustering.Inference GraphClustering.Cycle GraphClustering.Early GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.Cube GraphClustering.GraphSample
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering


variable {ℓ m : ℕ} [NeZero ℓ] {i j : Fin ℓ} {g : Given} {P : Population ℓ}
variable {S : Set (Cube.Coords ℓ)} {z : Point i j g} {r M a u B : ℝ}

/-- The error is integrated over the prior. The estimator can use an arbitrary
random seed conditional on the observed graphs and feature arrays. -/
theorem lemma12_second (hij : i < j) (h : Region P a u S z r M)
    (hm : m = 2 * dimension ℓ g) (hB : 1 ≤ B) :
    ∃ ε c : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 0 < c ∧ ∀ᶠ n in atTop, ∀ p, Probe.Side n p B →
      ∀ f : Estimator (GraphSample.Data m n p),
        ENNReal.ofReal (c/√(clock 1 n)) ≤
          ∫⁻ x, failure (law (h.pop 1 x) m n p) f (h.pop 1 x).covariance ε ∂uniform z r := by
  let _ : NeZero m := ⟨(Early.nonzero hij hm).ne'⟩
  obtain ⟨ε,c,hε,hε',hc,hb⟩ := BoundaryRisk.fixed h hm hB
  refine ⟨ε,c,hε,hε',hc,?_⟩
  filter_upwards [hb,prior_kernel h m (levels := fun _ => 1) tendsto_const_nhds] with n hn hp
  intro p hs f
  refine (hn p hs (pull measurable_forget f)).trans_eq ?_
  apply lintegral_congr
  intro x
  have := (hp p).2 x
  exact (failure_pull measurable_forget f _ _ _).symm

end GraphClustering
end
