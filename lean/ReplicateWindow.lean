module

public import ReplicateFine

/-! A deterministic sample-size criterion and its three distance regimes. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Probe GraphClustering.Angular
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Replicate

variable {m n p : ℕ}
variable {l Δ C c e R u T W : ℝ} {J j : ℕ} {κ : ℕ → ℝ}
variable {b B : ℝ} {t : Design b B}

def decayRate (b c : ℝ) := min (c/(2*b)) (1/4)
def gain (l C : ℝ) (n : ℕ) := (l-1)/2 + C/√n

def fineConst (t : Design b B) (m : ℕ) (C c W : ℝ) :=
  gaussConst C (decayRate b c) ^ m * tailConst m 2 + leadConst C W m + restConst t C m

theorem rate_positive (hb : 0 < b) (hc : 0 < c) : 0 < decayRate b c := by
  unfold decayRate
  positivity

theorem rate_small (hb : 1 ≤ b) (hc : 0 < c) : decayRate b c ≤ c/2 := by
  refine (min_le_left _ _).trans ?_
  exact div_le_div_of_nonneg_left hc.le (by norm_num) (by linarith)

theorem rate_aspect (hb : 1 ≤ b) (hc : 0 < c) (hs : Side n p b) :
    decayRate b c * p ≤ c*n := by
  have h := (le_div_iff₀ (by positivity : 0 < 2*b)).mp
    (show decayRate b c ≤ c/(2*b) from min_le_left _ _)
  have hh : decayRate b c*b ≤ c := by linarith
  refine (mul_le_mul_of_nonneg_left hs.reverse
    (rate_positive (zero_lt_one.trans_le hb) hc).le).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hh (by positivity)

theorem fineConst_bounds (t : Design b B) (m : ℕ) (hb : 1 ≤ b) (hC : 0 < C) (hc : 0 < c)
    (hW : 0 ≤ W) :
    0 < fineConst t m C c W ∧
    gaussConst C (decayRate b c)^m * tailConst m 2 ≤ fineConst t m C c W ∧
    leadConst C W m ≤ fineConst t m C c W ∧ restConst t C m ≤ fineConst t m C c W := by
  have hg := gaussConst_pos hC (rate_positive (zero_lt_one.trans_le hb) hc)
  have ht := tailConst_pos m 2
  have hp := t.prefactor_pos
  have h1 : 0 < gaussConst C (decayRate b c)^m * tailConst m 2 := by positivity
  have h2 : 0 ≤ leadConst C W m := by unfold leadConst; positivity
  have h3 : 0 < restConst t C m := by unfold restConst; positivity
  unfold fineConst
  refine ⟨by linarith,by linarith,by linarith,by linarith⟩

structure Regimes (t : Design b B) (m n p J : ℕ) (l C c e R T W u : ℝ) : Prop where
  aspect : Side n p b
  big : 1 ≤ b
  factor : 0 < C
  penalty : 0 < c
  align : 0 ≤ B
  width : 0 ≤ W
  cost : 0 ≤ u
  time : 0 ≤ T
  last : 1 ≤ J
  outer : gain l C n ≤ c/2 * spacing J ^ 2
  inner : gain l C n ≤ -(decayRate b c * exp (-T)^2) ∨
    (Damping t m n p l C c R u (reserve m n) ∧
      √p*R ≤ W*(1+T)*exp T ∧ √p ≤ (n:ℝ) ∧
      1 ≤ n*R ∧ (n:ℝ)^(-(1/3:ℝ)) ≤ R ∧ B*R ≤ 1 ∧
      e+|1-l| ≤ 2*R ∧ gain l C n + decayRate b c * exp (-T)^2 ≤ c*((B-2)*R))

theorem spacing_anti {i j : ℕ} (h : i ≤ j) : spacing j ≤ spacing i := by
  simpa only [one_div,spacing] using one_div_le_one_div_of_le (by positivity : (0:ℝ) < 2^i)
    (pow_le_pow_right₀ (by norm_num) h)

theorem Regimes.negative_shell (h : Regimes t m n p J l C c e R T W u)
    (hj : j ≤ J) (hd : spacing j ≤ Δ) :
    quadratic l Δ C c n ≤ -(decayRate b c * spacing j ^ 2) := by
  have hc := h.penalty
  have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (spacing_pos J).le (spacing_anti hj) 2)
    (by positivity : 0 ≤ c/2)
  have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (spacing_pos j).le hd 2) hc.le
  have h3 := mul_le_mul_of_nonneg_right (rate_small h.big hc) (sq_nonneg (spacing j))
  change gain l C n - c*Δ^2 ≤ _
  linarith only [h.outer,h1,h2,h3]

theorem Regimes.positive_case (h : Regimes t m n p J l C c e R T W u)
    (hd : ¬quadratic l Δ C c n ≤ -(decayRate b c * exp (-T)^2)) :
    Damping t m n p l C c R u (reserve m n) ∧
      √p*R ≤ W*(1+T)*exp T ∧ √p ≤ (n:ℝ) ∧
      1 ≤ n*R ∧ (n:ℝ)^(-(1/3:ℝ)) ≤ R ∧ B*R ≤ 1 ∧ e+|1-l|+Δ^2 ≤ B*R := by
  change ¬gain l C n - c*Δ^2 ≤ _ at hd
  rcases h.inner with hh|⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
  · exact False.elim (hd ((sub_le_self _ (mul_nonneg h.penalty.le (sq_nonneg Δ))).trans hh))
  · have he : Δ^2 ≤ (B-2)*R := le_of_mul_le_mul_left (by linarith only [hd,h8]) h.penalty
    exact ⟨h1,h2,h3,h4,h5,h6,by linarith only [he,h7]⟩


end GraphClustering.Replicate
end
