module

public import ShortSearchNoise
public import MatrixSearchGeneralBound

/-! Reuse the shell mean bounds on the short grid. A profile further than
r contributes at most a constant plus m times log(1/r) to the mean. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory
open scoped Classical Topology ENNReal NNReal RealInnerProductSpace ProbabilityTheory
namespace GraphClustering.ShortSearch

open GraphClustering.Cycle Replicate ShortGaussian MatrixSearch

variable {I Ω : Type} {m n p d J l j : ℕ} {C K a ε b r : ℝ}
variable {s : General.Setup I Ω m n p} {g : I}

def slack (m : ℕ) (C : ℝ) := ScaleData.allowance m (C^2/2)

theorem slack_nonneg (m : ℕ) (C : ℝ) : 0 ≤ slack m C := by
  unfold slack ScaleData.allowance
  positivity

def farMean (m : ℕ) (C r : ℝ) := slack m C + m * log (2/r)

theorem log_nonnegative (hr : 0 < r) (hr' : r ≤ 1) : 0 ≤ log (1/r) :=
  log_nonneg ((one_le_div hr).mpr hr')

theorem farMean_nonneg (m : ℕ) (C : ℝ) (hr : 0 < r) (hr' : r ≤ 1) :
    0 ≤ farMean m C r := by
  have h : 0 ≤ log (2/r) := log_nonneg ((one_le_div hr).mpr (by linarith))
  exact add_nonneg (slack_nonneg _ _) (by positivity)

theorem farMean_bound (m : ℕ) (C : ℝ) (hr : 0 < r) (hr' : r ≤ 1) :
    1 + farMean m C r ≤ (1 + slack m C + m) * (1 + log (1/r)) := by
  have h := log_nonnegative hr hr'
  have he : log (2/r) ≤ 1 + log (1/r) := by
    rw [log_div (by norm_num) hr.ne', log_div (by norm_num) hr.ne',log_one]
    linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  unfold farMean
  linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) m),
    mul_nonneg (slack_nonneg m C) h,h]

theorem far (hs : General.Verified s d J C K a ε) (hC : 2 ≤ C)
    (hj : j ∈ Icc 1 (searchHorizon n)) (hg : g ∈ s.entries j)
    (hr : 0 < r) (hd : r < s.dist j g) :
    ScaleData.center (s.A j g) j ≤ farMean m C r := by
  obtain ⟨hz,hz',hu,hp,he⟩ := hs.geometry j hj g hg
  let h := General.shell j (s.dist j g)
  have hw : (2:ℝ)^h * s.dist j g ≤ 2 := General.shell_width _ hz'
  obtain ⟨hh,hsep⟩ := General.shell_of_distance (General.shell_le _ _) hz hu hs.nonneg hp he
    (hw.trans hC) (hs.cutoff j hj) General.shell_separated
  have hl : (h:ℝ) * log 2 ≤ log (2/r) := by
    rw [← log_pow]
    exact log_le_log (by positivity)
      ((le_div_iff₀ hr).mpr ((mul_le_mul_of_nonneg_left hd.le (by positivity)).trans hw))
  refine (ScaleData.center_upper (hs.conditional j hj g hg).2.2.1 hh
    (by positivity) hsep).trans ?_
  rw [farMean,add_comm (slack m C),slack]
  exact add_le_add ((cycleTime_bounds _ _).2.trans
    (mul_le_mul_of_nonneg_left hl (by positivity))) le_rfl

theorem close (hs : General.Verified s d J C K a ε) (hj : j ∈ Icc 1 J)
    (hg : g ∈ s.entries j) (hw : s.dist j g ≤ C / (2:ℝ)^j) :
    cycleTime m j - slack m C ≤ ScaleData.center (s.A j g) j := by
  have hj' : j ∈ Icc 1 (searchHorizon n) :=
    Icc_subset_Icc_right hs.horizon hj
  obtain ⟨hz,_,hu,hp,he⟩ := hs.geometry j hj' g hg
  have h : (2:ℝ)^j * s.dist j g ≤ C := by rwa [mul_comm, ← le_div_iff₀ (by positivity)]
  obtain ⟨hh,_⟩ := General.shell_of_distance le_rfl hz hu hs.nonneg hp he h
    (hs.cutoff j hj') (by simp)
  exact ScaleData.center_lower (hs.conditional j hj' g hg).2.2.1 hh
    (by positivity) (hs.near j hj)

end GraphClustering.ShortSearch
end
