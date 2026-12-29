module

public import RowStatsConstants
public import RowStatsRisk

/-! A single clipped ratio for every population at a fixed positive level. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.Inference GraphClustering.PairTest GraphClustering.Replicate GraphClustering.Cycle GraphClustering.LoadingPath
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.RowStats

variable {ℓ n p m : ℕ} {P : Population ℓ} {F : Classes ℓ}
variable {δ R b l u v a c M K t : ℝ} {η : Param ℓ} {g : Cube.Given}


theorem subcritical_upper (F : Classes ℓ) (g : Cube.Given)
    (hl : 0 < l) (hb : 1 ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ p, Probe.Side n p b → ∀ m : ℕ, 0 < m →
      GraphSample.mse F g m n p l ≤ ENNReal.ofReal (C/m) := by
  let _ : NeZero ℓ := ⟨by have := F.size; omega⟩
  obtain ⟨R,hR,hreg⟩ := uniform_regime F
  obtain ⟨a,M,ha,hM,hd⟩ := denominators F hl hb
  let W := 2*b + 8*M + 12*M^2
  let H := 4*(R^2+R)
  let v := max W (max H (H*W))
  have hb' := zero_lt_one.trans_le hb
  have hR' := zero_lt_one.trans_le hR
  have hw : 0 < W := by unfold W; positivity
  have hh : 0 < H := by unfold H; positivity
  have hv : 0 < v := hw.trans_le (le_max_left _ _)
  refine ⟨constant a M * (3*v),by unfold constant; positivity,?_⟩
  filter_upwards [hreg] with n hn p hs m hm
  refine iInf_le_of_le (fun _ => rule a M) ?_
  refine iSup_le fun P => iSup_le fun hP => ?_
  obtain ⟨hg,hD⟩ := hd hs P hP
  have hp : price P n p / n ≤ W := range_price hs ha hg
  exact risk (hn _ hP.1) hs ha hg hD (hp.trans (le_max_left _ _))
    ((le_max_left _ _).trans (le_max_right _ _))
    ((mul_le_mul_of_nonneg_left hp hh.le).trans ((le_max_right _ _).trans (le_max_right _ _))) hm

end GraphClustering.RowStats
end
