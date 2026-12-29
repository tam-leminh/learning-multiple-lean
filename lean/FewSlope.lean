module

public import IntervalFamily
public import Boundary

/-! Lemma 9. The positive excess and the coefficient of log n are chosen before the exclusion tolerance. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Replicate GraphClustering.Interval
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Few

variable {m n d j p : ℕ} {L b A c₀ l r V C ξ : ℝ} {levels ε : ℕ → ℝ}


def slope (m d : ℕ) := ((d : ℝ) - m/2)/4

theorem positive (h : m < 2*d) : 0 < slope m d := by
  have : (m : ℝ) < 2*d := by exact_mod_cast h
  unfold slope
  linarith

theorem choose_excess (h : m < 2*d) (b A : ℝ) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧
      6 * ((m*b/2)*A^2) * c₀^(1/3:ℝ) ≤ slope m d := by
  have he : Tendsto (fun x : ℝ => 6 * ((m*b/2)*A^2) * x^(1/3:ℝ))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hc : Continuous (fun x : ℝ => 6 * ((m*b/2)*A^2) * x^(1/3:ℝ)) :=
      continuous_const.mul (continuous_id.rpow_const fun _ => Or.inr (by norm_num))
    simpa [Real.zero_rpow (by norm_num : (1/3:ℝ) ≠ 0)] using
      (hc.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  have hsmall : ∀ᶠ x in 𝓝[>] (0:ℝ), x ≤ 1 :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).eventually_le_const zero_lt_one
  have hpos : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x := self_mem_nhdsWithin
  obtain ⟨x,hx,hx',hx''⟩ := (hpos.and (hsmall.and (he.eventually_le_const (positive h)))).exists
  exact ⟨x,hx,hx',hx''⟩

theorem charge_le (h : m < 2*d) (hn : 0 < n) (ht : 0 ≤ clock l n)
    (hc : 6 * ((m*b/2)*A^2) * c₀^(1/3:ℝ) ≤ slope m d) :
    surcharge m n b A c₀ l ≤ slope m d * clock l n := by
  unfold surcharge excess
  split
  next hl =>
    have hp : 0 ≤ Path.scale n := by unfold Path.scale; positivity
    rw [clock_fine hn ((sub_nonpos.mpr hl.le).trans hp)]
    have hg := log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)
    linarith only [mul_le_mul_of_nonneg_right hc hg]
  next => simpa only [mul_zero,zero_mul] using mul_nonneg (positive h).le ht

theorem barriers (h : m < 2*d) (hL : 1 ≤ L) (ht : L ≤ clock l n) :
    Cutoffs l n (1+slope m d) (shellBarrier m d L) := by
  intro j hj
  obtain ⟨hj,hj'⟩ := mem_Icc.mp hj
  have hs : shellScale j ≤ clock l n :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj' : (j:ℝ) ≤ last l n)
      (log_nonneg (by norm_num : (1:ℝ) ≤ 2))).trans (last_scale (hL.trans ht))
  have hp := positive h
  have hu : 0 ≤ L + slope m d * shellScale j :=
    add_nonneg (zero_le_one.trans hL) (mul_nonneg hp.le (s_nonneg j))
  unfold slope at hu
  rw [shellBarrier,ite_eq_right (by omega),abs_of_nonneg hu,add_mul,one_mul]
  exact add_le_add ht (mul_le_mul_of_nonneg_left hs hp.le)

end GraphClustering.Few
end
