module

public import EmpiricalVariance

/-! A simultaneous weighted count bound over all degrees. -/

@[expose] public section
noncomputable section
open Finset Filter Real GraphClustering.Degree
open scoped Topology ContDiff Classical
namespace GraphClustering.Empirical

variable {n ℓ : ℕ} {η : Param ℓ} {τ δ R C : ℝ} {s t : ℂ}
open MeasureTheory GraphClustering.LocalLaw GraphClustering.PairTest GraphClustering.Path
open scoped ENNReal
variable {i j : Fin n} {P : Population ℓ} {k : ℕ}
open ProbabilityTheory
variable {K ε : ℝ}


def tail (k : ℕ) := Pressure.scale k * (3/4)^k

theorem tail_summable : Summable tail := by
  have h := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)).add
    (summable_pow_mul_geometric_of_norm_lt_one 2 (by norm_num : ‖(3/4:ℝ)‖ < 1))
  unfold tail
  simpa only [Pressure.scale,add_mul,one_mul] using h

theorem tail_nonneg (k : ℕ) : 0 ≤ tail k := by unfold tail Pressure.scale; positivity

def cost (R : ℝ) := (risk R+1) * ∑' j, tail j

theorem cost_pos (hR : 1 ≤ R) : 0 < cost R := by
  have ht : 0 < ∑' j, tail j :=
    lt_of_lt_of_le (show 0 < tail 0 by norm_num [tail,Pressure.scale])
      (tail_summable.le_tsum 0 fun i _ => tail_nonneg i)
  have := risk_pos hR
  unfold cost
  positivity

def Test.partialSum (F : Test ℓ) (P : Population ℓ) (S : Finset ℕ) (v : Vertex n ℓ) :=
  ∑ k ∈ S, Pressure.scale k * |F.error P k v|

theorem Test.partial_integrable [NeZero ℓ] (F : Test ℓ) (h : Regime P n R) (S : Finset ℕ) :
    Integrable (F.partialSum P S) (law P n) :=
  integrable_finsetSum S fun k _ => (F.integrable_error h k).abs.const_mul _

theorem Test.partial_mean [NeZero ℓ] (F : Test ℓ) (h : Regime P n R) (S : Finset ℕ) :
    ∫ v, F.partialSum P S v ∂law P n ≤ cost R * √n := by
  have hh := risk_pos h.valid.big
  refine le_trans (b := (risk R+1)*√n * ∑ k ∈ S, tail k) ?_ ?_
  · rw [mul_sum]
    unfold partialSum
    rw [integral_finsetSum _ (fun k _ => (F.integrable_error h k).abs.const_mul _)]
    refine sum_le_sum fun k _ => ?_
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (F.absolute_error h k)
      (by unfold Pressure.scale; positivity : 0 ≤ Pressure.scale k)).trans_eq
        (by unfold tail; ring)
  · exact (mul_le_mul_of_nonneg_left (tail_summable.sum_le_tsum S (fun i _ => tail_nonneg i))
      (by positivity : 0 ≤ (risk R+1)*√n)).trans_eq (by unfold cost; ring)

def Test.close (F : Test ℓ) (P : Population ℓ) (ε : ℝ) (v : Vertex n ℓ) :=
  Pressure.Close (deg v) (F.atVertex v) (F.rate P) ε

theorem Test.close_iff (F : Test ℓ) (P : Population ℓ) (ε : ℝ) (v : Vertex n ℓ) :
    F.close P ε v ↔ ∀ S, F.partialSum P S v ≤ ε := by
  simp only [close,Pressure.Close,partialSum,F.error_eq]

theorem Test.meas_close (F : Test ℓ) (P : Population ℓ) (ε : ℝ) :
    MeasurableSet {v : Vertex n ℓ | F.close P ε v} := by
  simp_rw [F.close_iff,Set.ofPred_forall]
  refine MeasurableSet.iInter fun S => measurableSet_le ?_ measurable_const
  unfold partialSum
  simp only [← Real.norm_eq_abs]
  exact Finset.measurable_fun_sum _ fun k _ => (F.meas_error P k).norm.const_mul _

theorem Test.close_bound [NeZero ℓ] (F : Test ℓ) (h : Regime P n R) (hK : 0 < K) :
    law P n {v | ¬F.close P (K*√n) v} ≤ ENNReal.ofReal (cost R/K) := by
  have := h.prob
  have hn := h.pos
  let A (S : Finset ℕ) := {v : Vertex n ℓ | K*√n < F.partialSum P S v}
  have hd : Directed (· ⊆ ·) A := by
    have hm : Monotone A := by
      intro S T hST v hv
      change K*√n < F.partialSum P T v
      change K*√n < F.partialSum P S v at hv
      refine hv.trans_le (sum_le_sum_of_subset_of_nonneg hST ?_)
      exact fun k _ _ => mul_nonneg (by unfold Pressure.scale; positivity) (abs_nonneg _)
    exact hm.directed_le
  rw [show {v : Vertex n ℓ | ¬F.close P (K*√n) v} = ⋃ S, A S by
    ext v; simp [A,F.close_iff],hd.measure_iUnion]
  apply iSup_le
  intro S
  have hm := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall (fun v => show 0 ≤ F.partialSum P S v from
      sum_nonneg fun k _ => mul_nonneg (by unfold Pressure.scale; positivity) (abs_nonneg _)))
    (F.partial_integrable h S) (K*√n)
  refine le_trans (measure_mono (show A S ⊆ {v | K*√n ≤ F.partialSum P S v} from
    fun v hv => (show K*√n < F.partialSum P S v from hv).le)) ?_
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
  apply ENNReal.ofReal_le_ofReal
  rw [← measureReal_def]
  apply le_of_mul_le_mul_left _ (show 0 < K*√n by positivity)
  exact (hm.trans (F.partial_mean h S)).trans_eq (by field_simp)

end GraphClustering.Empirical
end
