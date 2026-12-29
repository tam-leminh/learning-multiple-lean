module

public import PropOneNullSmall
public import Lemma25

/-! Elementary estimates converting the quartic large-angle bound to an exponential tail. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory GraphClustering.Degree GraphClustering.LocalLaw
open scoped Topology ENNReal RealInnerProductSpace Classical
open ProbabilityTheory GraphClustering.PairTest GraphClustering.Reference GraphClustering.Probe
open GraphClustering.Angular GraphClustering.Likelihood GraphClustering.PairCount
namespace GraphClustering.Recovery

variable {n p ℓ : ℕ} {δ T K H b y ε : ℝ} {P : Population ℓ}
variable {w v : E p} {g : Graph n} {a : Aux n ℓ} {x j : Draw n ℓ} {z t : Loads n}
variable {U : Set (Vertex n ℓ)}


theorem beta_small [NeZero ℓ] (h : Range P δ T) (hn : 0 < n)
    (hw : ‖Three.U w‖^2 ≤ 2) (hv : ‖Three.U v‖^2 ≤ 2)
    {u : ℝ} (hu : 0 < u) (he : 0 < ε)
    (hy : scaled w v ^ 2 ≤ (u*ε/16)^2*n) :
    2 * |beta P P n w v| ≤ u*ε/2 := by
  have ha : P.ν*P.ν * ‖Three.U w‖^2 * ‖Three.U v‖^2 ≤ (2:ℝ)*2*2 :=
    mul_le_mul (mul_le_mul h.self.strength_le hw (sq_nonneg _) (by norm_num)) hv
      (sq_nonneg _) (by norm_num)
  have hb : n * beta P P n w v ^ 2 ≤ 2*2*2 * ((u*ε/16)^2*n) :=
    (coeff_sq w v P.strength.le P.strength.le hn).trans_le
      (mul_le_mul ha hy (sq_nonneg _) (by norm_num))
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_abs]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < n by positivity)
  linarith only [hb,show 0 ≤ u^2*ε^2*n by positivity]

theorem exponential_small {c : ℝ} (hc : 0 < c) (A : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, A*n*exp (-c*n) ≤ ε := by
  filter_upwards [eventually_gt_atTop 0,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (4*A/(ε*c^2)))] with n hn hx
  have hy := (div_le_iff₀ (by positivity : 0 < ε*c^2)).mp hx
  have h₁ : (c*n/2)^2 ≤ exp (c*n) := by
    conv_rhs => rw [show c*(n:ℝ) = c*n/2+c*n/2 by ring,exp_add,← sq]
    have hl : 0 ≤ c*(n:ℝ)/2 := by positivity
    nlinarith only [hl,add_one_le_exp (c*(n:ℝ)/2),exp_pos (c*(n:ℝ)/2)]
  rw [neg_mul,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  exact le_trans (by linarith only [mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg (α := ℝ) n)])
    (mul_le_mul_of_nonneg_left h₁ he.le)

end GraphClustering.Recovery
end
