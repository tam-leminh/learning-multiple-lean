module

public import EarlyDetects
public import GraphSearchWindow

/-! The last retained scale leaves room for both graph approximation errors and the subcritical deficit. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Replicate GraphClustering.Interval GraphClustering.Few GraphClustering.Inference GraphClustering.SearchLimit GraphClustering.Probe
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Early

variable {Θ G X : Type} [MeasurableSpace Θ] [MeasurableSpace G] [MeasurableSpace X]
variable {m n d j k p : ℕ} {l T b r A α V W C c₀ ε ξ a η z K : ℝ} {levels : ℕ → ℝ}
variable {P : Θ → Experiment G X n p} {E : Experiment G X n p} {q : Measure G}
variable {μ : Measure Θ} {c : Θ → ℝ} {gap : Θ → Θ → ℝ}
variable {t : Probe.Design b (probeTolerance r)} {κ : ℕ → ℝ}
variable {D c M : ℝ}


def traceLoss (c : ℝ) (n : ℕ) := Path.traceFactor (1/2) * (c*Path.scale n)

structure Precise (n : ℕ) (D c M l C : ℝ) : Prop where
  radial : M/√n ≤ 1/2
  rate : graphError D c M n ≤ C * log n * (n:ℝ)^(-1/3:ℝ)
  common : ∀ j ≤ last l n,
    max (graphError D c M n) (traceLoss c n) + (1-√l) ≤ ((4:ℝ)^j)⁻¹/2

def envelope (b D c M : ℝ) :=
  max (b^2) (max (graphErrorBound D c M) (Path.traceFactor (1/2)*c))

theorem precision_ready (b : ℝ) (hD : 0 < D) (hc : 0 < c) (hM : 0 < M)
    (hl : Tendsto levels atTop (𝓝 1)) :
    ∀ᶠ n in atTop, Precise n D c M (levels n) (envelope b D c M) := by
  let C := envelope b D c M
  have hp : 0 ≤ C := le_trans (sq_nonneg b) (le_max_left _ _)
  have ht := (small_at_last hl C).add (Cycle.ScaleData.deficit_decay (clock_inf hl))
  rw [add_zero] at ht
  have hm : Tendsto (fun n : ℕ => M/√n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [ht.eventually_le_const (by norm_num : (0:ℝ) < 1/2),
    hm.eventually_le_const (by norm_num : (0:ℝ) < 1/2),
    log_inf.eventually (eventually_ge_atTop 1),eventually_gt_atTop 0] with n hx hm' hL hn
  have hs := scale_pos hn
  have hu : max (graphError D c M n) (traceLoss c n) ≤ C * log n * Path.scale n := by
    have hh : C ≤ C * log n := le_mul_of_one_le_right hp hL
    refine max_le ((graph_error hD hc hM hn).2.trans ?_) ?_
    · exact mul_le_mul_of_nonneg_right ((le_max_of_le_right (le_max_left _ _)).trans hh) hs.le
    · rw [traceLoss,← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((le_max_of_le_right (le_max_right _ _)).trans hh) hs.le
  refine ⟨hm',?_,?_⟩
  · rw [neg_div]
    exact (le_max_left _ _).trans hu
  intro j hj
  have h0 : 0 ≤ log n := by linarith
  have h1 := add_le_add hu (GraphSearch.deficit_root (l := levels n) hn)
  refine h1.trans ?_
  rw [show ((4:ℝ)^j)⁻¹/2 = 1/2/(4:ℝ)^j by ring]
  rw [le_div_iff₀ (by positivity),mul_comm]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) hj)
    (by positivity)).trans ?_
  rw [mul_add]
  exact hx

theorem accuracy (h : Precise n D c M l C) (hl : l ≤ 1) (hj : j ≤ last l n)
    {r x y : ℝ} (hr : |r| ≤ spacing j)
    (hx : |x-√l*(1-r^2/2)| ≤ graphError D c M n)
    (hy : |y-(1-r^2/2)| ≤ traceLoss c n) :
    |x| ≤ 1+C*log n*(n:ℝ)^(-1/3:ℝ) ∧
    |x-1| ≤ ((4:ℝ)^j)⁻¹ ∧ |y-1| ≤ ((4:ℝ)^j)⁻¹ := by
  have hu : √l ≤ 1 := Real.sqrt_le_one.mpr hl
  have h0 := Real.sqrt_nonneg l
  have hr' : r^2 ≤ ((4:ℝ)^j)⁻¹ := by
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) hr 2).trans_eq ?_
    rw [spacing,inv_pow,← pow_mul,mul_comm j,pow_mul]
    norm_num
  have he : ((4:ℝ)^j)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hw := h.common j hj
  have he₁ := (le_max_left _ (traceLoss c n)).trans (le_sub_iff_add_le.mpr hw)
  have he₂ := (le_max_right (graphError D c M n) _).trans (le_sub_iff_add_le.mpr hw)
  rw [abs_le] at hx hy
  have hs : √l*(1-r^2/2) ≤ 1 := by nlinarith [mul_nonneg h0 (sq_nonneg r)]
  have hs' : √l*(1-r^2/2) ≥ √l - ((4:ℝ)^j)⁻¹/2 := by
    nlinarith [mul_le_mul_of_nonneg_right hu (sq_nonneg r)]
  have hd : 0 ≤ √l*(1-r^2/2) := mul_nonneg h0 (by linarith)
  refine ⟨abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩⟩
  · linarith only [hd,hx.1,h.rate]
  · linarith only [hs,hx.2,h.rate]
  · linarith only [hx.1,hs',he₁]
  · linarith only [hx.2,hs,he₁,hu,show 0 ≤ ((4:ℝ)^j)⁻¹ by positivity]
  · linarith only [hy.1,hr',he₂,hu]
  · linarith only [hy.2,he₂,hu,sq_nonneg r,show 0 ≤ ((4:ℝ)^j)⁻¹ by positivity]

end GraphClustering.Early
end
