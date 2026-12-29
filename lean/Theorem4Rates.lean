module

public import Lemma12Second
public import BoundaryRate

/-! Theorem 4(ii). Matching fixed-tolerance error and mean squared error rates for the boundary class. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Replicate GraphClustering.Interval GraphClustering.Few GraphClustering.Inference GraphClustering.Cycle GraphClustering.Early GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.Cube GraphClustering.GraphSample
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering


variable {ℓ m : ℕ} {g : Given} {B : ℝ}

theorem theorem4_ii (F : Classes ℓ) (hm : m = 2 * dimension ℓ g) (hB : 1 ≤ B) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ Matching F g m B ε := by
  have hsize := F.size
  let _ : NeZero ℓ := ⟨by omega⟩
  obtain ⟨i,j,hij,z,r,M,P,E,hE,hP,h⟩ := prior_cube F g
  let _ : NeZero m := ⟨(Early.nonzero hij hm).ne'⟩
  let _ := uniform_prob z h.radius
  obtain ⟨ε,c,hε,hε',hc,hb⟩ := lemma12_second hij h hm hB
  refine ⟨ε,hε,hε',matching_of_lower hm hB hε ⟨c,hc,?_⟩⟩
  filter_upwards [hb,(clock_inf (levels := fun _ => 1) tendsto_const_nhds).eventually
    (eventually_gt_atTop 0)] with n hn ht
  intro p hp
  have hd := (div_le_div_of_nonneg_left hc.le (Real.sqrt_pos.mpr ht)
    (Real.sqrt_le_sqrt (by linarith only [clock_bound hp.hn 1,ht] : clock 1 n ≤ log n)))
  refine (ENNReal.ofReal_le_ofReal hd).trans (le_iInf fun f => ?_)
  let y := ⨆ Q, ⨆ _ : Q ∈ F.atLevel 1,
    failure (law Q m n p) (f (CandidateNet.supplied g Q)) Q.covariance ε
  refine (hn p hp (f (information P g 1))).trans
    ((lintegral_mono (g := fun _ => y) ?_).trans (by simp [y]))
  intro x
  refine le_iSup_of_le (h.pop 1 x) (le_iSup_of_le (at_level hE hP h one_pos x) ?_)
  rw [common_info]

end GraphClustering
end
