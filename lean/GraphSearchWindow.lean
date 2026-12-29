module

public import GraphSearchGeometry

/-! Uniform overlap, target and cutoff inequalities in the transition window. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical ENNReal Topology RealInnerProductSpace
namespace GraphClustering.GraphSearch

open Degree LocalLaw CandidateNet Inference Cube Replicate GraphClustering.Cycle MatrixSearch GraphInputs

variable {ℓ m n p : ℕ} [NeZero ℓ] {F : Classes ℓ} {B₁ B₂ C K A l α δ : ℝ}
variable {P : Population ℓ} {ξ : Param ℓ} {g : Given} {S : Setup F B₁}
variable {vs : Fin m → PairTest.Vertex n ℓ} {ws : Fin m → Fin p → ℝ}
variable {levels : ℕ → ℝ}

theorem excess_root (l : ℝ) : max (√l - 1) 0 ≤ max (l - 1) 0 := by
  by_cases hl : l ≤ 1
  · exact max_le (le_trans (sub_nonpos.mpr (Real.sqrt_le_one.mpr hl))
      (le_max_right _ _)) (le_max_right _ _)
  · have h : √l ≤ l := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
    exact max_le_max (sub_le_sub_right h _) le_rfl

theorem deficit_root (hn : 0 < n) : 1 - √l ≤ exp (-2 * clock l n) := by
  rw [clock_id hn]
  by_cases hl : l ≤ 1
  · have h : l ≤ √l := by
      by_cases hp : l ≤ 0
      · exact hp.trans (Real.sqrt_nonneg _)
      exact le_of_sq_le_sq (by rw [Real.sq_sqrt (by linarith)]; nlinarith) (Real.sqrt_nonneg _)
    exact (sub_le_sub_left h _).trans (le_max_of_le_left (le_max_left _ _))
  · have h : 1 ≤ √l := by
      simpa using Real.sqrt_le_sqrt (show 1 ≤ l by linarith)
    exact (sub_nonpos.mpr h).trans (le_max_of_le_left (le_max_right _ _))

structure WindowBounds (S : Setup F B₁) (n : ℕ) (l K C : ℝ) : Prop where
  positive : 0 < n
  clock : 1 ≤ Replicate.clock l n
  noise : 2 * S.targetRate C * CandidateNet.noise n ≤ Path.scale n
  cutoff : ∀ j ≤ searchHorizon n,
    (4:ℝ)^j * (K * Path.scale n + max (√l - 1) 0) ≤ 1
  near : ∀ j ≤ last l n, (4:ℝ)^j * (K * Path.scale n + |1 - √l|) ≤ 1
  overlap : ∀ P ∈ F.atLevel l, ∀ ξ, InBox (F.δ/2) (F.R+1) ξ →
    dist ξ P.η ≤ C * CandidateNet.noise n → ∀ e : Triple ℓ,
    Valid ξ (F.weak/2) F.strong B₁ e →
    0 ≤ affinity P ξ e ∧ K * Path.scale n ≤ √l * affinity P ξ e

theorem window_bounds (S : Setup F B₁) (C : ℝ) (hK : 1 ≤ K)
    (hA : 0 < A) (hw : Window levels A) :
    ∀ᶠ n : ℕ in atTop, WindowBounds S n (levels n) K C := by
  obtain ⟨c, hc, hh⟩ := affinity_eventually S
  have hk := zero_lt_one.trans_le hK
  have he : Tendsto (fun n => K * Path.scale n) atTop (𝓝 0) := by
    simpa using Replicate.scale_zero.const_mul K
  have ht : Tendsto (fun n => √(levels n)) atTop (𝓝 1) := by
    simpa using hw.1.sqrt
  have hT := clock_inf hw.1
  have htests := ScaleData.cutoff_tests hT (show 0 ≤ K + A by positivity)
  filter_upwards [eventually_gt_atTop 0, log_inf.eventually (eventually_ge_atTop 1),
    hT.eventually (eventually_ge_atTop 1), he.eventually_le_const (half_pos hc),
    ht.eventually_const_le (by norm_num : (1:ℝ)/2 < 1), hw.2, hh C, htests,
    noise_le_scale (2 * S.targetRate C)] with n hn hlog hclock he' ht' hu ha hcut hnoise
  have hp := (scale_pos hn).le
  have hbd : K * Path.scale n + max (√(levels n) - 1) 0 ≤
      (K + A) * (n:ℝ)^(-(1:ℝ)/3) * log n := by
    rw [← rho_eq hn] at hu
    have h₁ : K * Path.scale n ≤ K * Path.scale n * log n :=
      le_mul_of_one_le_right (mul_nonneg hk.le hp) hlog
    have h₂ := (excess_root (levels n)).trans (hu.trans
      (mul_le_mul_of_nonneg_left (rho_le hlog) hA.le))
    refine (add_le_add h₁ h₂).trans_eq ?_
    rw [Path.scale, neg_div]
    ring
  have hh (j : ℕ) (hj : j ≤ searchHorizon n) :=
    hcut j _ _ hj (mul_nonneg hk.le hp) hbd (deficit_root hn)
  refine ⟨hn, hclock, hnoise, fun j hj => (hh j hj).1,
    fun j hj => (hh j (hj.trans (last_search hn hclock))).2 hj, ?_⟩
  intro P hP ξ hξ hd e hvalid
  have hover := ha P _ hP ξ hξ hd e hvalid
  exact ⟨hc.le.trans hover, he'.trans (by
    rw [show c / 2 = (1/2) * c by ring]
    exact mul_le_mul ht' hover hc.le (Real.sqrt_nonneg _))⟩

end GraphClustering.GraphSearch
end
