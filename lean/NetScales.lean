module

public import ReplicateScales
public import NetRecover

/-! Simultaneous control of the mesh slack at the observable and effective cutoffs. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.Cube GraphClustering.Replicate GraphClustering.Cycle
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.CandidateNet


variable {ℓ : ℕ} [NeZero ℓ] {δ R τ₀ τ B c C K L U V a b r s t : ℝ}
variable {η ξ : Param ℓ} {e f : Triple ℓ} {u v : Vec ℓ} {g : Given}

variable {n : ℕ} {M D : ℝ} {P : Population ℓ}
variable {B₀ l : ℝ}
variable {levels : ℕ → ℝ} {A : ℝ}


def noise (n : ℕ) := √(log n/n)

theorem noise_range (hn : 0 < n) (hl : 1 ≤ log n) :
    1/(n:ℝ) ≤ noise n ∧ noise n ≤ log n * Path.scale n := by
  have h0 := zero_le_one.trans hl
  have h₁ : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have h₂ : √(n:ℝ) ≤ n := sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
  have h₃ : √(log n) ≤ log n := sqrt_le_iff.mpr ⟨h0,by nlinarith⟩
  rw [noise,sqrt_div h0]
  constructor
  · exact div_le_div₀ (by positivity)
      (by rw [← Real.sqrt_one]; exact sqrt_le_sqrt hl) (by positivity) h₂
  rw [div_eq_mul_inv]
  exact mul_le_mul h₃ (scale_floor hn) (by positivity) h0

theorem noise_zero : Tendsto noise atTop (𝓝 0) := by
  have hh := log_scale 1 (1/3) (by norm_num)
  simp only [Real.rpow_one] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (Eventually.of_forall fun _ => sqrt_nonneg _) ?_
  filter_upwards [eventually_gt_atTop 0,Replicate.log_inf.eventually (eventually_ge_atTop 1)]
    with n hn hl
  exact (noise_range hn hl).2

def Window (levels : ℕ → ℝ) (A : ℝ) : Prop :=
  Tendsto levels atTop (𝓝 1) ∧
    ∀ᶠ n in atTop, max (levels n - 1) 0 ≤ A*(log n/n)^(1/3:ℝ)

theorem Window.slack (hw : Window levels A) (hA : 0 < A) (hC : 1 ≤ C) :
    ∀ᶠ n in atTop, ∀ j ≤ searchHorizon n,
      C*noise n ≤ spacing j^2 ∧ (j ≤ last (levels n) n → |levels n - 1| ≤ spacing j^2) := by
  have hc := zero_lt_one.trans_le hC
  filter_upwards [eventually_gt_atTop 0,Replicate.log_inf.eventually (eventually_ge_atTop 1),
    hw.2,ScaleData.cutoff_tests (clock_inf hw.1) (add_nonneg hc.le hA.le)] with n hn hl hlev hu
  have hε : 0 ≤ C*noise n := mul_nonneg hc.le (sqrt_nonneg _)
  have hb : C*noise n + max (levels n - 1) 0 ≤
      (C+A)*(n:ℝ)^(-(1:ℝ)/3)*log n := by
    rw [← rho_eq hn] at hlev
    refine (add_le_add (mul_le_mul_of_nonneg_left (noise_range hn hl).2 hc.le)
      (hlev.trans (mul_le_mul_of_nonneg_left (rho_le hl) hA.le))).trans_eq ?_
    rw [Path.scale,neg_div]
    ring
  have hd : 1-levels n ≤ exp (-2*clock (levels n) n) := by
    rw [clock_id hn]
    exact le_max_of_le_left (le_max_left _ _)
  intro j hj
  have hh := hu j _ _ hj hε hb hd
  have hp : 0 < (4:ℝ)^j := by positivity
  constructor
  · apply le_of_mul_le_mul_left _ hp
    rw [spacing_sq]
    exact le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (le_max_right _ _)) hp.le) hh.1
  intro hj'
  apply le_of_mul_le_mul_left _ hp
  rw [spacing_sq,abs_sub_comm]
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hε) hp.le).trans (hh.2 hj')

structure Ready (ℓ n : ℕ) (δ R τ₀ τ B₀ B U C l : ℝ) : Prop where
  size : 0 < n
  level : 1/2 ≤ l
  mesh : 1/(n:ℝ) ≤ C*noise n
  small : C*noise n ≤ τ₀
  mass : U*(C*noise n) ≤ 1/4
  room : U*(C*noise n) ≤ B-B₀
  accurate : Accurate ℓ n δ R τ B
  slack : ∀ j ≤ searchHorizon n,
    C*noise n ≤ spacing j^2 ∧ (j ≤ last l n → |l - 1| ≤ spacing j^2)

theorem Window.ready (ℓ : ℕ) [NeZero ℓ] (hw : Window levels A) (hA : 0 < A)
    (hC : 1 ≤ C) (hδ : 0 < δ) (R U : ℝ) (ht : 0 < τ₀) (hτ : τ < 1)
    (hB : B₀ < B) (hB' : B < 1) :
    ∀ᶠ n in atTop, Ready ℓ n δ R τ₀ τ B₀ B U C (levels n) := by
  have he := noise_zero.const_mul C
  rw [mul_zero] at he
  have hu := he.const_mul U
  rw [mul_zero] at hu
  filter_upwards [eventually_gt_atTop 0,Replicate.log_inf.eventually (eventually_ge_atTop 1),
    hw.1.eventually_const_le (by norm_num : (1:ℝ)/2 < 1),
    he.eventually_le_const ht,hu.eventually_le_const (by norm_num : (0:ℝ) < 1/4),
    hu.eventually_le_const (sub_pos.mpr hB),accurate ℓ hδ R hτ hB',hw.slack hA hC]
      with n hn hlog hl ht' hm hb ha hj
  exact ⟨hn,hl,(noise_range hn hlog).1.trans (le_mul_of_one_le_left (sqrt_nonneg _) hC),
    ht',hm,hb,ha,hj⟩

omit [NeZero ℓ] in
theorem Ready.close (h : Ready ℓ n δ R τ₀ τ B₀ B U C l) (he : dist ξ P.η ≤ C*noise n) :
    Close n P ξ τ₀ B₀ B U (C*noise n) :=
  ⟨h.size,h.mesh,he,h.small,h.mass,h.room⟩

end GraphClustering.CandidateNet
end
