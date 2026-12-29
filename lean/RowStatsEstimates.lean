module

public import RowStatsObservation

/-! Three statistics of one observed network and their finite-size moments. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.Inference GraphClustering.PairTest GraphClustering.Replicate GraphClustering.Cycle GraphClustering.LoadingPath GraphClustering.Empirical
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.RowStats

variable {ℓ n p m : ℕ} {P : Population ℓ} {F : Classes ℓ}
variable {δ R b l u v a c M K t : ℝ} {η : Param ℓ} {g : Cube.Given}
variable [NeZero ℓ] {i : Fin n} {h : Regime P n R}


def total (G : Graph n) := ∑ i, degrees G i
def plain (Y : Obs n p) := (n:ℝ)⁻¹ * rowSum (fun _ _ => 1) Y
def linked (Y : Obs n p) := ((n:ℝ)-1)⁻¹ * rowSum degrees Y
def density (Y : Obs n p) := ((n:ℝ)-1)⁻¹ * total Y.1

theorem total_bound (h : Regime P n R) : Bound (law P n) (fun v => total (graph v))
    (((n:ℝ)-1) * P.D) ((n:ℝ)^2 * (R^2+R)) := by
  have hm := graph_int h (fun G => (total G)^2)
  refine ⟨(memLp_two_iff_integrable_sq (graph_int h total).1).mpr hm,degrees_sum h,?_⟩
  have hsq (G : Graph n) : total G ^ 2 ≤ n * normSum (degrees G) := by
    simpa [total,normSum] using
      (sum_mul_sq_le_sq_mul_sq univ (fun _ => (1:ℝ)) (degrees G))
  refine (integral_mono hm ((graph_int h (fun G => normSum (degrees G))).const_mul (n:ℝ))
    (fun v => hsq (graph v))).trans ?_
  rw [integral_const_mul,sq (n:ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left (degrees_sq h) (by positivity)

omit [NeZero ℓ] in
theorem ratio_sq (h : Regime P n R) : ((n:ℝ)-1)⁻¹^2 * n^2 ≤ (4:ℝ) := by
  have hn : (2:ℝ) ≤ n := by linarith [h.size,h.valid.big]
  rw [← mul_pow,← div_eq_inv_mul]
  have hq : 0 < (n:ℝ)-1 := by linarith
  have hb : (n:ℝ)/(n-1) ≤ 2 := (div_le_iff₀ hq).mpr (by linarith)
  nlinarith [show 0 ≤ (n:ℝ)/(n-1) by positivity]

theorem density_bound (h : Regime P n R) (p : ℕ) :
    Bound (oneLaw P n p) density P.D (4*(R^2+R)) := by
  have hn : (2:ℝ) ≤ n := by linarith [h.size,h.valid.big]
  have hh := (total_bound h).move (G := graph) (Y := total)
    (show MeasurePreserving graph (law P n) ((law P n).map graph) from ⟨graph_meas,rfl⟩)
    (measurable_of_countable _)
  have hw := (hh.map (observed_graph h p)).scale ((n:ℝ)-1)⁻¹
  rw [inv_mul_cancel_left₀ (by linarith : (n:ℝ)-1 ≠ 0)] at hw
  refine hw.weaken ?_
  rw [← mul_assoc]
  have ha : 0 ≤ R := zero_le_one.trans h.valid.big
  exact mul_le_mul_of_nonneg_right (ratio_sq h) (by positivity)

theorem plain_bound (h : Regime P n R) (hs : Probe.Side n p b) :
    Bound (oneLaw P n p) plain (gain P n p) (price P n p / n) := by
  have := h.prob
  have hn := h.pos
  have hp := (row_bound h hs (fun _ _ => 1)).scale (n:ℝ)⁻¹
  rw [unweighted_sum h,mul_comm (gain P n p) (n:ℝ),inv_mul_cancel_left₀ (by positivity : (n:ℝ) ≠ 0)] at hp
  apply hp.weaken
  simp only [normSum,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,
    integral_const,probReal_univ,one_smul]
  exact le_of_eq (by field_simp)

theorem linked_bound (h : Regime P n R) (hs : Probe.Side n p b) :
    Bound (oneLaw P n p) linked (gain P n p * (P.D * (1 + P.covariance)))
      (4*(R^2+R)*(price P n p / n)) := by
  have hn : (2:ℝ) ≤ n := by linarith [h.size,h.valid.big]
  have hn' := h.pos
  have hp := (row_bound h hs degrees).scale ((n:ℝ)-1)⁻¹
  rw [weighted_sum h,mul_left_comm (gain P n p),inv_mul_cancel_left₀
    (by linarith : (n:ℝ)-1 ≠ 0)] at hp
  apply hp.weaken
  have ha : 0 ≤ R := zero_le_one.trans h.valid.big
  have hpr := price_pos P hs
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (degrees_sq h) hpr.le) (sq_nonneg _)).trans ?_
  calc
    _ = (((n:ℝ)-1)⁻¹^2*n^2)*(R^2+R)*(price P n p/n) := by field_simp
    _ ≤ _ := by gcongr; exact ratio_sq h

end GraphClustering.RowStats
end
