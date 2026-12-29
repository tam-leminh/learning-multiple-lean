module

public import ThreeWeights

/-! A concentration bound for arbitrary coordinate subsets, uniform in their sizes. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real InnerProductSpace ContinuousLinearMap GraphClustering.Probe GraphClustering.Angular
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Three

variable {n p : ℕ}
variable {K η : ℝ}


def deviation (s : Finset (Fin n)) (z : E n) := ∑ i ∈ s, (z i ^ 2 - 1)

theorem mdeviation (s : Finset (Fin n)) : Measurable (deviation s) := by
  unfold deviation
  fun_prop

theorem deviation_mgf (s : Finset (Fin n)) {t : ℝ} (ht : t ≤ 1/4) :
    (∫⁻ z, ex (t*deviation s z) ∂stdGaussian (E n)) ≤ ex (n*(4*t^2)) := by
  let a := fun i => if i ∈ s then t else 0
  have hh (i) : a i ≤ 1/4 := by unfold a; split <;> linarith
  have h := tilt_sum a (fun _ => 0) hh
  rw [← map_pi_eq_stdGaussian,lintegral_map (mex (g := fun z => t*deviation s z) (measurable_const.mul
    (mdeviation s))) (WithLp.measurable_toLp _ _)]
  refine le_trans (le_of_eq ?_) (h.trans (ex_mono ?_))
  · refine lintegral_congr fun x => ?_
    simp [a,deviation,← mul_sum,ite_mul]
  · calc
      _ ≤ ∑ _i : Fin n, 4*t^2 := by
        refine sum_le_sum fun i _ => ?_
        unfold a
        split <;> simp [sq_nonneg]
      _ = _ := by simp

theorem deviation_tail (s : Finset (Fin n)) (hn : 0 < n) (hk : 0 < K) (hs : K ≤ √n) :
    stdGaussian (E n) {z | K*√n ≤ |deviation s z|} ≤ 2*ex (-K^2/16) := by
  have hh : (0:ℝ) < n := by positivity
  let t := K/(8*√n)
  have ht : 0 < t := by unfold t; positivity
  have hu : t ≤ 1/4 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  refine ex_abs_tail (a := n*(4*t^2)) (mdeviation s) ht ?_ ?_
  · intro u he
    rw [← he,sq_abs]
    exact deviation_mgf s ((le_abs_self _).trans (he.le.trans hu))
  · unfold t
    apply le_of_eq
    field_simp
    rw [Real.sq_sqrt hh.le]
    ring

def margin (η : ℝ) := 4 * √(log (8/η))

theorem margin_positive (he : 0 < η) (he' : η < 1) : 0 < margin η := by
  have hl := Real.log_pos (show 1 < 8/η by rw [lt_div_iff₀ he]; linarith)
  unfold margin
  positivity

theorem margin_cost (he : 0 < η) (he' : η < 1) :
    8*ex (-(margin η)^2/16) = ENNReal.ofReal η := by
  have hl := Real.log_pos (show 1 < 8/η by rw [lt_div_iff₀ he]; linarith)
  rw [margin,mul_pow,Real.sq_sqrt hl.le,ex,show -(4^2*log (8/η))/16 = -log (8/η) by ring,
    exp_neg,exp_log (by positivity),← ENNReal.ofReal_ofNat (n := 8),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

end GraphClustering.Three
end
