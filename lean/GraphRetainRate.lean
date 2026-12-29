module

public import GraphRetain

/-! The exceptional probability for the fitted matrix comparison is O(1/n). -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical ENNReal Topology RealInnerProductSpace
namespace GraphClustering.GraphRetain

open Degree LocalLaw CandidateNet Inference Cube Replicate GraphInputs ProbabilityTheory

variable {ℓ n p : ℕ} {F : Classes ℓ} {B₁ B₂ A b : ℝ}
variable {P : Population ℓ} {levels : ℕ → ℝ}


theorem radial_rate (hb : 1 ≤ b) :
    ∀ᶠ n : ℕ in atTop, MatrixInputs.cost 1 b n ≤ ENNReal.ofReal (8 / n) := by
  have hb' : 0 < b := by linarith
  have h := ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).const_mul_left
    ((12*b)^2*16)).bound (by norm_num : (0:ℝ) < 1)
  filter_upwards [eventually_gt_atTop 0, tendsto_natCast_atTop_atTop.eventually h] with n hn h'
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  rw [Real.norm_of_nonneg (by have := log_natCast_nonneg n; positivity),
    Real.norm_of_nonneg (by positivity), one_mul] at h'
  have he : MatrixInputs.threshold b n = (n:ℝ) ^ (1/6:ℝ) / (12*b) := by
    rw [MatrixInputs.threshold, Path.scale, Real.sqrt_eq_rpow,
      ← Real.rpow_add hp, show (1/2:ℝ) + -(1/3) = 1/6 by norm_num]
  have hq : -(MatrixInputs.threshold b n)^2 / 16 ≤ -log n := by
    rw [he,div_pow,← Real.rpow_mul_natCast hp.le,show (1/6:ℝ)*(↑(2:ℕ)) = 1/3 by norm_num]
    field_simp
    linarith
  have hx := Real.exp_le_exp.mpr hq
  rw [Real.exp_neg,Real.exp_log hp] at hx
  rw [MatrixInputs.cost,Nat.cast_one,one_mul,Probe.ex,div_eq_mul_inv (8:ℝ),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 8)]
  norm_num
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal hx) 8

theorem cost_rate (m : ℕ) (hb : 1 ≤ b) (W : ℝ) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ᶠ n : ℕ in atTop, cost m b W n ≤ ENNReal.ofReal (H / n) := by
  refine ⟨max 1 (m * (8 + |W|)),le_max_left _ _,?_⟩
  filter_upwards [radial_rate hb] with n hn
  calc
    cost m b W n ≤ (m : ℝ≥0∞) * (ENNReal.ofReal (8 / n) + ENNReal.ofReal (|W| / n)) := by
      exact mul_le_mul_right (add_le_add hn (ENNReal.ofReal_le_ofReal
        (div_le_div_of_nonneg_right (le_abs_self _) (Nat.cast_nonneg n)))) _
    _ = ENNReal.ofReal ((m * (8 + |W|)) / n) := by
      rw [mul_div_assoc,add_div,ENNReal.ofReal_mul (Nat.cast_nonneg m),ENNReal.ofReal_natCast,
        ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg n))

theorem retain_rate [NeZero ℓ] (m : ℕ) [NeZero m] (S : Setup F B₁)
    (hB : B₁ < B₂) (hB' : B₂ < 1) (hb : 1 ≤ b) (hA : 0 < A)
    (hw : Window levels A) (g : Given) :
    ∃ C K : ℝ, 1 ≤ C ∧ 1 ≤ K ∧ ∃ H : ℝ, 1 ≤ H ∧
    ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, Probe.Side n p b → ∀ P ∈ F.atLevel (levels n),
      let law := Path.Basis.walkLaw (n := n) P (CandidateNet.fit F)
      IsProbabilityMeasure law ∧
      ∃ E : Set (Fin m → Probe.E p × PairTest.Vertex n ℓ), MeasurableSet E ∧
        iid m ((stdGaussian (Probe.E p)).prod law) Eᶜ ≤ ENNReal.ofReal (H / n) ∧
        ∀ x ∈ E, let ξ := CandidateNet.fit F (x 0).2.1.2.1
                 Quality S n P ξ g C (levels n) ∧
                 ∀ i, Control F B₁ B₂ P ξ (x i).2 (fun j => (x i).1 j) (levels n) K := by
  obtain ⟨C,K,hC,hK,W,he⟩ := retain_explicit m S hB hB' hb hA hw g
  obtain ⟨H,hH,hcost⟩ := cost_rate m hb W
  refine ⟨C,K,hC,hK,H,hH,?_⟩
  filter_upwards [he,hcost] with n hn hc p hs P hP law
  obtain ⟨hprob,E,hE,hbnd,hgood⟩ := hn p hs P hP
  exact ⟨hprob,E,hE,hbnd.trans hc,hgood⟩

end GraphClustering.GraphRetain
end
