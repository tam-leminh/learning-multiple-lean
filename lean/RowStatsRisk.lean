module

public import RowStatsAverage
public import RowStatsEstimates
public import GraphRisk
public import ShortSearchOutput

/-! The deterministic covariance rule and its squared loss under the observed experiment. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.Inference GraphClustering.PairTest GraphClustering.Replicate GraphClustering.Cycle GraphClustering.LoadingPath GraphClustering.Empirical
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.RowStats

variable {ℓ n p m : ℕ} {P : Population ℓ} {F : Classes ℓ}
variable {δ R b l u v a c M K t : ℝ} {η : Param ℓ} {g : Cube.Given}
variable [NeZero ℓ] {i : Fin n} {h : Regime P n R}


def unpack (Y : GraphSample.Data m n p) (i : Fin m) : Obs n p := (Y.1 i,Y.2 i)

theorem unpack_meas : Measurable (unpack (m := m) (n := n) (p := p)) := by
  unfold unpack
  fun_prop

def estimate (a M : ℝ) (Y : GraphSample.Data m n p) :=
  output a M plain density linked (unpack Y)

theorem estimate_meas (a M : ℝ) : Measurable (estimate (m := m) (n := n) (p := p) a M) :=
by
    have h₀ : Measurable (plain (n := n) (p := p)) :=
      measurable_const.mul (rowSum_meas (fun _ _ => 1))
    have h₁ : Measurable (linked (n := n) (p := p)) :=
      measurable_const.mul (rowSum_meas degrees)
    have h₂ : Measurable (density (n := n) (p := p)) :=
      measurable_const.mul ((measurable_of_countable (total (n := n))).comp measurable_fst)
    exact (measurable_output a M h₀ h₂ h₁).comp unpack_meas

def rule (a M : ℝ) : Estimator (GraphSample.Data m n p) :=
  deterministic (estimate a M) (estimate_meas a M)

theorem deterministic_loss {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hf : Measurable f) (c : ℝ) :
    GraphSample.squaredLoss μ (deterministic f hf) c =
      ∫⁻ x, ENNReal.ofReal ((f x - c)^2) ∂μ := by
  change (∫⁻ w : Ω × Unit, ENNReal.ofReal ((f w.1 - c)^2) ∂μ ⊗ₘ Kernel.const Ω (Measure.dirac ())) = _
  rw [Measure.compProd_const]
  exact measurePreserving_fst.lintegral_comp (f := fun x => ENNReal.ofReal ((f x - c)^2)) (by fun_prop)

theorem risk (h : Regime P n R) (hs : Probe.Side n p b)
    (ha : 0 < a) (hA : gain P n p ∈ Set.Icc a M) (hD : P.D ∈ Set.Icc a M)
    (hv₁ : price P n p / n ≤ v) (hv₂ : 4*(R^2+R) ≤ v)
    (hv₃ : 4*(R^2+R)*(price P n p / n) ≤ v) (hm : 0 < m) :
    GraphSample.squaredLoss (GraphSample.law P m n p) (rule a M) P.covariance ≤
      ENNReal.ofReal (constant a M * (3*v)/m) := by
  have := draw_prob h p
  have := one_prob h p
  have hp := pack_preserving P m n p
  have : IsProbabilityMeasure (GraphSample.law P m n p) := by
    constructor
    rw [← hp.map_eq,Measure.map_apply hp.measurable MeasurableSet.univ,Set.preimage_univ,measure_univ]
  have hme : Measurable (fun x : GraphSample.Data m n p =>
      ENNReal.ofReal ((estimate a M x - P.covariance)^2)) := by
    have := estimate_meas (m := m) (n := n) (p := p) a M
    fun_prop
  rw [rule,deterministic_loss,← hp.lintegral_comp hme]
  exact average_error ha hA hD (ShortSearch.covariance_le P)
    ((plain_bound h hs).weaken hv₁) ((density_bound h p).weaken hv₂)
    ((linked_bound h hs).weaken hv₃) hm

end GraphClustering.RowStats
end
