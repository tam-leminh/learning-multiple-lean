module

public import EarlyMixed
public import PairedSurvival

/-! A uniform positive margin for the outer shell of the paired comparison. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Replicate GraphClustering.Interval GraphClustering.Few GraphClustering.Inference GraphClustering.Cycle GraphClustering.Early GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.Reference
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.BoundaryRisk

variable {m n p j J d : ℕ}
variable {b a T A C c B R F H K V W D Δ ε η ξ r L u : ℝ}
variable {ℓ : ℕ} [NeZero ℓ] {P Q : Population ℓ} {δ B₀ B₁ B₂ δ₀ : ℝ}


theorem overlap (h : Partners P Q δ T) :
    profileMin T (1-δ) (1-δ) ≤ 1- Reference.gap P Q ^ 2/2 := by
  obtain ⟨d,hd,hP⟩ := h.left.box
  have ht := sub_lt_self (1:ℝ) h.left.pos
  have hm := profile_min_le hd hP ht ht h.left.admissible h.admissible
  have hp := profileProduct_hasSum hd hP ht h.left.admissible h.admissible
  rw [rawNorm_eq hd hP ht h.left.admissible,rawNorm_eq hd hP ht h.admissible,
    P.raw_product,show rawProduct P.η Q.triple Q.triple = Q.Phi by
      rw [← h.same,Q.raw_product]] at hp
  rw [h.unit_gap]
  exact hm.trans_eq hp.tsum_eq

structure Separation (D c C δ T : ℝ) (n : ℕ) : Prop where
  radial : C / √n ≤ 1/2
  signal : graphError D c C n ≤ profileMin T (1-δ) (1-δ)
  trace : traceLoss c n ≤ profileMin T (1-δ) (1-δ)
  drift : ∀ j : ℕ, (j:ℝ) ≤ clock 1 n ^ (1/8:ℝ) → (4:ℝ)^j * traceLoss c n ≤ (1/2)/8

theorem separation_ready (hD : 0 < D) (hc : 0 < c) (hC : 0 < C)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (hT : 1 ≤ T) :
    ∀ᶠ n in atTop, Separation D c C δ T n := by
  have h₀ : 0 < profileMin T (1-δ) (1-δ) := by
    have hx : 0 < 1 - (1-δ)^2 := by nlinarith
    have hy : 0 < 1 - (1-δ) := by linarith
    have hz : 0 < T := by linarith
    unfold profileMin
    positivity
  let E := Path.traceFactor (1/2) * c
  have hE : 0 < E := by unfold E Path.traceFactor; positivity
  have ht := clock_inf (levels := fun _ => 1) tendsto_const_nhds
  have hr := Paired.drift_event ht ((eventually_gt_atTop 0).mono fun _ hn => clock_bound hn 1)
    hE.le (by norm_num : (0:ℝ) < (1/2)/8)
  have hs := scale_zero.const_mul (graphErrorBound D c C)
  have hu := scale_zero.const_mul E
  rw [mul_zero] at hs hu
  filter_upwards [direction_half C,hs.eventually_le_const h₀,hu.eventually_le_const h₀,hr,
    eventually_gt_atTop 0] with n hd hs' hu' hw hn
  have he : traceLoss c n = E * Path.scale n := (mul_assoc _ _ _).symm
  refine ⟨hd,(graph_error hD hc hC hn).2.trans hs',he.trans_le hu',?_⟩
  exact fun j hj => hw j hj _ he.le

end GraphClustering.BoundaryRisk
end
